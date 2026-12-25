module

public import NHBandPoisson.CrossoverBulkPhysicalMixedKernelBound

/-! The mixed quadratic trace of the physical scalar determinant
vanishes under the product of the angular and positive-frame laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Matrix
open scoped BigOperators Fin.CommRing Kronecker Topology ComplexOrder

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "M[" k "]" => Matrix (Fin (k+1)) (Fin (k+1)) ℂ
local notation "Pair[" l "," k "]" => (Fin l→HermitianMatrixCoordinates (k+1))×(J[l]→HermitianMatrixCoordinates (k+1))
local notation "Block[" k "]" => GinibreSpecialLinearBlocks (M[k])

def crossoverBulkPhysicalMixedTrace (a : ℂ) (R V Y : J[l]→M[k]) (A : J[l]→Block[k])
    (x : J[l]→HermitianMatrixCoordinates (k+1)) : ℂ :=
  let B (j : J[l]) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l+1)).symm j)) (x j)
  let T := ginibreRingScalarDeterminantTerms a R
    (fun i ↦ ((‖a‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear Y i)
    V (fun i ↦ (-Complex.I) • Y i) A B
  let G₀ := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:Matrix (Fin (k+1)×Fin (k+1)) _ ℂ)
  let U := ∑ c,(T c).embed (T c).leftLinearTensor
  let W := ∑ c,(T c).embed (T c).rightLinearTensor
  let E := ∑ c,(T c).embed (T c).mixedQuadraticTensor
  (G₀⁻¹*E).trace-((G₀⁻¹*U)*(G₀⁻¹*W)).trace

set_option maxHeartbeats 4000000 in
theorem tendsto_measureReal_crossoverBulkPhysicalMixedTrace_norm_gt
    {δ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1) (a : ℕ→ℂ) (W : ℕ→ℝ) (hW : Tendsto W atTop atTop)
    (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)] (l : ℕ→ℕ) (hl : Tendsto l atTop atTop)
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) (W n)).PosDef)
    (Y : ∀ n,Ω n→J[l n]→M[k]) (hY : ∀ n z i,(Y n z i).IsHermitian)
    (hy : ∀ n,Measurable (fun z i ↦ (Y n z i).trace.re))
    {B : ℝ} (hB : 0≤B) (hEnergy : ∀ᶠ n in atTop,
      Integrable (fun z ↦ ∑ i,((Y n z i).trace.re)^2) (ν n) ∧
      (∫ z,∑ i,((Y n z i).trace.re)^2 ∂ν n)≤B)
    (R V : ∀ n,Ω n×(Fin (l n)→HermitianMatrixCoordinates (k+1))→J[l n]→M[k])
    (A : ∀ n,Ω n×(Fin (l n)→HermitianMatrixCoordinates (k+1))→J[l n]→Block[k])
    {ε : ℝ} (hε : 0<ε) :
    let ρ (n : ℕ) := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    Tendsto (fun n ↦ ((ν n).prod (ρ n)).real {z | ε<‖crossoverBulkPhysicalMixedTrace (a n)
      (R n z) (V n z) (Y n z.1) (A n z) (ginibreFrameCloseCoordinates z.2)‖}) atTop (𝓝 0) := by
  intro ρ
  let q (n : ℕ) := ‖a n‖^2
  let ρ' (n : ℕ) := crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (k+1)
  let c (n : ℕ) (j : J[l n]) := crossoverBulkPhysicalMixedKernel (a n) j
  let y (n : ℕ) (z : Ω n) (i : J[l n]) := (Y n z i).trace.re
  obtain ⟨C,hC,hCoeff⟩ := exists_sum_norm_crossoverBulkPhysicalMixedKernel_le hδ
  have hC' : ∀ᶠ n in atTop,(∑ j,‖c n j‖)≤C := by
    filter_upwards [hl.eventually_ge_atTop 2,hBulk] with n hn ha
    exact hCoeff (l n) (by omega) (a n) ha
  have hBulk' : ∀ᶠ n in atTop,0≤q n ∧ q n≤1-δ :=
    hBulk.mono fun n hn ↦ ⟨sq_nonneg _,by unfold q; linarith only [hn]⟩
  have hLim := tendsto_measureReal_crossoverBulkMixedPositiveFrameBridge_norm_gt (k:=k) hδ hδ₁ q W hW
    hBulk' ν l hl c hC hC' y hy hB hEnergy hε
  refine hLim.congr' ?_
  filter_upwards [hBulk] with n hn
  let F (z : Ω n×Pair[l n,k]) : Ω n×(Fin (l n)→HermitianMatrixCoordinates (k+1)) :=
    Prod.map id Prod.fst z
  let D : Set (Ω n×(Fin (l n)→HermitianMatrixCoordinates (k+1))) :=
    {z | ε<‖crossoverBulkMixedMassLag (c n)
      (hermitianMatrixOfCoordinates ∘ ginibreFrameCloseCoordinates z.2) (y n z.1)‖}
  have hD : MeasurableSet D := by
    apply measurableSet_lt measurable_const
    unfold crossoverBulkMixedMassLag crossoverBulkMixedScalarLag
    change Measurable (fun z : Ω n×(Fin (l n)→HermitianMatrixCoordinates (k+1)) ↦
      ‖∑ j,c n j*∑ i : J[l n],
        ((hermitianMatrixOfCoordinates (ginibreFrameCloseCoordinates z.2 i)).trace.re:ℂ)*
          (y n z.1 (i+j):ℂ)‖)
    have hX (i : J[l n]) : Measurable (fun z : Ω n×(Fin (l n)→HermitianMatrixCoordinates (k+1)) ↦
        (hermitianMatrixOfCoordinates (ginibreFrameCloseCoordinates z.2 i)).trace.re) :=
      by
        simp only [Matrix.trace,Matrix.diag_apply,Complex.re_sum,hermitianMatrixOfCoordinates_diag,Complex.ofReal_re]
        exact Finset.measurable_sum _ fun j _ ↦
          (measurable_pi_apply j).comp (measurable_fst.comp
            ((measurable_pi_apply i).comp (measurable_ginibreFrameCloseCoordinates.comp measurable_snd)))
    have hZ (i : J[l n]) : Measurable (fun z : Ω n×(Fin (l n)→HermitianMatrixCoordinates (k+1)) ↦
      y n z.1 i) := (measurable_pi_apply i).comp ((hy n).comp measurable_fst)
    exact (Finset.measurable_sum _ fun j _ ↦
      (Finset.measurable_sum _ fun i _ ↦
        (Complex.continuous_ofReal.measurable.comp (hX i)).mul
          (Complex.continuous_ofReal.measurable.comp (hZ (i+j)))).const_mul _).norm
  have hE (z : Ω n×(Fin (l n)→HermitianMatrixCoordinates (k+1))) :
      crossoverBulkPhysicalMixedTrace (a n) (R n z) (V n z) (Y n z.1) (A n z)
        (ginibreFrameCloseCoordinates z.2)=
      crossoverBulkMixedMassLag (c n) (hermitianMatrixOfCoordinates ∘ ginibreFrameCloseCoordinates z.2)
        (y n z.1) :=
    trace_shiftedTensorTerms_mixed_eq_crossoverBulkPhysicalMixedKernel (a n)
      (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
      _ _ _ _ _ (hY n z.1)
  simp only [hE]
  change ((ν n).prod (ρ' n)).real (F ⁻¹' D)=((ν n).prod (ρ n)).real D
  let : IsProbabilityMeasure (ρ' n) :=
    isProbabilityMeasure_crossoverHierarchicalFrameCoupling (l n) (q n) (W n) (hK n) (k+1)
  have hF : Measurable F := measurable_id.prodMap measurable_fst
  rw [Measure.real, Measure.real,← Measure.map_apply hF hD]
  change (((ν n).prod (ρ' n)).map (Prod.map id Prod.fst) D).toReal=_
  rw [← Measure.map_prod_map (ν n) (ρ' n) measurable_id measurable_fst,
    Measure.map_id,map_fst_crossoverHierarchicalFrameCoupling _ _ _ (hK n)]

end NHBandPoisson
