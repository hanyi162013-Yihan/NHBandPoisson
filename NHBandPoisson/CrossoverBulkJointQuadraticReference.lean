module

public import NHBandPoisson.CrossoverBulkReferenceNonradial
public import NHBandPoisson.CrossoverBulkRadialTraceProbability
public import NHBandPoisson.CrossoverBulkRadialMixedProbability
public import NHBandPoisson.CrossoverBulkLinearTraceIndependence

/-! The five contributions to the quadratic log converge jointly under
the product of the Wishart, angular, and closed positive references. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology Matrix.Norms.L2Operator ComplexOrder Kronecker Fin.CommRing

namespace NHBandPoisson

variable {k : ℕ}
local notation "J[" l "]" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "U" => ComplexUnitary F
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "Block" => GinibreSpecialLinearBlocks M

private theorem tendsto_measureReal_norm_sub_fst
    {E D : ℕ→Type*} [∀ n,MeasurableSpace (E n)] [∀ n,MeasurableSpace (D n)]
    (μ : ∀ n,Measure (E n)) (ν : ∀ n,Measure (D n))
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,IsProbabilityMeasure (ν n)]
    (f : ∀ n,E n→ℂ) (c : ℂ)
    (hf : ∀ e>0,Tendsto (fun n ↦ (μ n).real {x | e<‖f n x-c‖}) atTop (𝓝 0)) :
    ∀ e>0,Tendsto (fun n ↦ ((μ n).prod (ν n)).real {x | e<‖f n x.1-c‖}) atTop (𝓝 0) := by
  intro e he
  refine (hf e he).congr fun n ↦ ?_
  exact (measureReal_preimage_fst_prod_probability (μ n) (ν n) {x | e<‖f n x-c‖}).symm

private theorem tendsto_measureReal_norm_sub_snd
    {E D : ℕ→Type*} [∀ n,MeasurableSpace (E n)] [∀ n,MeasurableSpace (D n)]
    (μ : ∀ n,Measure (E n)) (ν : ∀ n,Measure (D n))
    [∀ n,IsProbabilityMeasure (μ n)] [∀ n,IsProbabilityMeasure (ν n)]
    (f : ∀ n,D n→ℂ) (c : ℂ)
    (hf : ∀ e>0,Tendsto (fun n ↦ (ν n).real {x | e<‖f n x-c‖}) atTop (𝓝 0)) :
    ∀ e>0,Tendsto (fun n ↦ ((μ n).prod (ν n)).real {x | e<‖f n x.2-c‖}) atTop (𝓝 0) := by
  intro e he
  refine (hf e he).congr fun n ↦ ?_
  exact (measureReal_preimage_snd_probability_prod (μ n) (ν n) {x | e<‖f n x-c‖}).symm

set_option maxHeartbeats 4500000 in
theorem exists_tendsto_measureReal_crossoverBulkShiftedScalarQuadratic_joint
    {δ τ : ℝ} (hδ : 0<δ) (hδ₁ : δ≤1)
    (a : ℕ→ℂ) (a₀ : ℂ) (ha : Tendsto a atTop (𝓝 a₀))
    (hA : δ≤1-‖a₀‖^2) (hBulk : ∀ n,δ≤1-‖a n‖^2)
    (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hl : Tendsto l atTop atTop) (hl₀ : ∀ n,1≤l n)
    (hτ : Tendsto (fun n ↦ ((l n+1:ℕ):ℝ)/((r n+1:ℕ):ℝ)) atTop (𝓝 τ))
    (hK : ∀ n,(ginibreCyclicComplexRowCovariance (l n) (‖a n‖^2) ((r n+1:ℕ):ℝ)).PosDef)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (Y : ∀ n,Ω n→J[l n]→M) (u : ∀ n,Ω n→J[l n]→U)
    (hY : ∀ n,Measurable (Y n)) (hHerm : ∀ n z i,(Y n z i).IsHermitian)
    (hY₂ : ∀ n,Integrable (fun z ↦ ∑ i,‖Y n z i‖^2) (ν n))
    {B D : ℝ} (hB : 0≤B) (hD : 0≤D)
    (hEnergy : ∀ᶠ n in atTop,(∫ z,∑ i,‖Y n z i‖^2 ∂ν n)≤B)
    (hTrace : ∀ᶠ n in atTop,Integrable (fun z ↦ ∑ i,((Y n z i).trace.re)^2) (ν n) ∧
      (∫ z,∑ i,((Y n z i).trace.re)^2 ∂ν n)≤D)
    (cCompact : ℂ)
    (hCompact : ∀ e>0,Tendsto (fun n ↦ (ν n).real {z |
      e<‖crossoverBulkPhysicalCompactTrace (a n) (fun _ ↦ 0) (fun _ ↦ 0) (Y n z)
        (fun _ ↦ ginibreSpecialFlatBlocks (k+1)) (fun _ ↦ ginibreSpecialFlatBlocks (k+1))-cCompact‖})
      atTop (𝓝 0)) :
    let W n := ((r n+1:ℕ):ℝ)
    let κ n := ginibreFrameHierarchicalLaw (l n) (‖a n‖^2) (W n) (hK n) (k+1)
    let μ n := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (r n+1) (k+1))
    let ρ n := (μ n).prod ((ν n).prod (κ n))
    ∃ c : ℂ,∀ e>0,Tendsto (fun n ↦ (ρ n).real {z |
      e<‖crossoverBulkShiftedScalarQuadratic (a n) (ginibreFrameCloseCoordinates z.2.2)
          z.1 (Y n z.2.1) (u n z.2.1)-c‖}) atTop (𝓝 0) := by
  intro W κ μ ρ
  let E n := J[l n]→M
  let K n := Fin (l n)→X
  let Ξ n := Ω n×K n
  let Δ n := E n×Ξ n
  let σ n := (ν n).prod (κ n)
  let η n := ginibreScaledWishartLaw (W n) (r n+1) (k+1)
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (r n+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : J[l n] ↦ η n))
  let : ∀ n,IsProbabilityMeasure (κ n) := fun n ↦ isProbabilityMeasure_ginibreFrameHierarchicalLaw _ _ (hK n) (k+1)
  let : ∀ n,IsProbabilityMeasure (σ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((ν n).prod (κ n)))
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((μ n).prod (σ n)))
  have hW (n : ℕ) : 0<W n := by unfold W; positivity
  have hr' : Tendsto (fun n ↦ r n+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_succ (r n)) hr
  have hWlim : Tendsto W atTop atTop := tendsto_natCast_atTop_atTop.comp hr'
  have hDisk (n : ℕ) : ‖a n‖≤1 := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by
    norm_num only [one_pow]
    linarith only [hBulk n,hδ])
  have hInv (n : ℕ) := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ (hBulk n)).1
  let Z n (z : Ξ n) := ginibreFrameCloseCoordinates z.2
  let V n (z : Ξ n) := Y n z.1
  let R₀ (n : ℕ) (_ : Ξ n) (_ : J[l n]) : M := 0
  let A₀ (n : ℕ) (_ : Ξ n) (_ : J[l n]) : Block := ginibreSpecialFlatBlocks (k+1)
  have hZ n : Measurable (Z n) := by
    change Measurable (ginibreFrameCloseCoordinates ∘ (Prod.snd : Ξ n→K n))
    exact measurable_ginibreFrameCloseCoordinates.comp measurable_snd
  have hV n : Measurable (V n) := by
    change Measurable (Y n ∘ (Prod.fst : Ξ n→Ω n))
    exact (hY n).comp measurable_fst
  have hVH n (z : Ξ n) i : (V n z i).IsHermitian := hHerm n z.1 i
  obtain ⟨hZ₂,hV₂,_,_,hTotal⟩ := exists_crossoverBulkNonradialReference_energy
    (k:=k) hδ hδ₁ a hBulk l hl₀ W hW hτ hK ν Y hY hY₂ hB hEnergy
  obtain ⟨cPos,hPos⟩ := exists_tendsto_measureReal_crossoverBulkPhysicalPositiveTrace_closedFrame
    (k:=k) hδ hδ₁ a a₀ ha hA (.of_forall hBulk) l hl W hWlim hτ hK
  have hTr n : Measurable (fun z i ↦ (Y n z i).trace.re) :=
    measurable_pi_iff.mpr fun i ↦ Complex.measurable_re.comp
      (continuous_id.matrix_trace.measurable.comp ((measurable_pi_apply i).comp (hY n)))
  let p n (z : K n) := crossoverBulkPhysicalPositiveTrace (a n) (ginibreFrameCloseCoordinates z)
  let c n (z : Ω n) := crossoverBulkPhysicalCompactTrace (a n) (fun _ ↦ 0) (fun _ ↦ 0) (Y n z)
    (fun _ ↦ ginibreSpecialFlatBlocks (k+1)) (fun _ ↦ ginibreSpecialFlatBlocks (k+1))
  let m n (z : Ξ n) := crossoverBulkPhysicalMixedTrace (a n) (R₀ n z) (R₀ n z) (V n z) (A₀ n z) (Z n z)
  let G n := ginibreFlatAugmentedSiteEdge (l n+1) (a n) ⊗ₖ (1:P)
  let d₁ n (z : E n) := (G n)⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ z i-1)
  let d n (z : E n) := ((d₁ n z)^2).trace
  let cRad := (((k+1:ℕ):ℂ))*crossoverRankOneInfiniteRegularTraceLagCoefficient a₀ 0 0 0*
    (τ*crossoverWishartRadialVariance (k+1):ℝ)
  let T n (z : Ξ n) := ginibreRingScalarDeterminantTerms (a n) (R₀ n z)
    (fun i ↦ ((‖a n‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear (V n z) i)
    (R₀ n z) (fun i ↦ (-Complex.I) • V n z i) (A₀ n z)
    (fun i ↦ crossoverBulkPhysicalSpecialLinear (Z n z ((finRotate (l n+1)).symm i)) (Z n z i))
  let s n (z : Δ n) := ((d₁ n z.1)*((G n)⁻¹*(∑ j,(T n z.2 j).linear))).trace
  have hp : ∀ e>0,Tendsto (fun n ↦ (ρ n).real {z : Δ n | e<‖p n z.2.2-cPos‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_sub_snd μ σ (fun n (z : Ξ n) ↦ p n z.2) cPos
      (tendsto_measureReal_norm_sub_snd ν κ p cPos hPos)
  have hc : ∀ e>0,Tendsto (fun n ↦ (ρ n).real {z : Δ n | e<‖c n z.2.1-cCompact‖}) atTop (𝓝 0) :=
    tendsto_measureReal_norm_sub_snd μ σ (fun n (z : Ξ n) ↦ c n z.1) cCompact
      (tendsto_measureReal_norm_sub_fst ν κ c cCompact hCompact)
  have hm₀ : ∀ e>0,Tendsto (fun n ↦ (σ n).real {z | e<‖m n z-(0:ℂ)‖}) atTop (𝓝 0) := by
    intro e he
    simp only [sub_zero]
    exact tendsto_measureReal_crossoverBulkPhysicalMixedTrace_norm_gt (k:=k) hδ hδ₁ a W hWlim
      (.of_forall hBulk) ν l hl hK Y hHerm hTr hD hTrace R₀ R₀ A₀ he
  have hm := tendsto_measureReal_norm_sub_snd μ σ m 0 hm₀
  have hd₀ : ∀ e>0,Tendsto (fun n ↦ (μ n).real {z | e<‖d n z-cRad‖}) atTop (𝓝 0) :=
    tendsto_measureReal_crossoverBulkRadialTrace_sub (k:=k+1)
      hδ hδ₁ a a₀ ha hA (.of_forall hBulk) r l hr hl hτ
  have hd : ∀ e>0,Tendsto (fun n ↦ (ρ n).real {z : Δ n | e<‖d n z.1/2-cRad/2‖}) atTop (𝓝 0) := by
    intro e he
    refine (tendsto_measureReal_norm_sub_fst μ σ d cRad hd₀ (2*e) (by positivity)).congr fun n ↦ ?_
    congr 1
    ext z
    change (2*e<‖d n z.1-cRad‖) ↔ e<‖d n z.1/2-cRad/2‖
    rw [← sub_div,norm_div,Complex.norm_ofNat,lt_div_iff₀ (by norm_num : 0<(2:ℝ)),mul_comm e]
  have hs : ∀ e>0,Tendsto (fun n ↦ (ρ n).real {z : Δ n | e<‖s n z-(0:ℂ)‖}) atTop (𝓝 0) := by
    intro e he
    simp only [sub_zero]
    exact tendsto_measureReal_crossoverBulkRadialMixedTrace_physical (k:=k) hδ a hDisk
      (.of_forall hBulk) r l hr hl σ R₀ R₀ V A₀ Z hV hZ hVH hZ₂ hV₂ hTotal e he
  let p' n (z : Δ n) := p n z.2.2
  let c' n (z : Δ n) := c n z.2.1
  let m' n (z : Δ n) := m n z.2
  let d' n (z : Δ n) := d n z.1/2
  have hpc := tendsto_measureReal_norm_add_sub_of_components (Ω:=Δ) ρ p' c' cPos cCompact hp hc
  have hpcm := tendsto_measureReal_norm_add_sub_of_components (Ω:=Δ) ρ (fun n z ↦ p' n z+c' n z)
    m' (cPos+cCompact) 0 hpc hm
  have hpcmd := tendsto_measureReal_norm_sub_of_components (Ω:=Δ) ρ
    (fun n z ↦ p' n z+c' n z+m' n z) d' (cPos+cCompact+0) (cRad/2) hpcm hd
  have hAll := tendsto_measureReal_norm_sub_of_components (Ω:=Δ) ρ
    (fun n z ↦ p' n z+c' n z+m' n z-d' n z) s (cPos+cCompact+0-cRad/2) 0 hpcmd hs
  refine ⟨cPos+cCompact-cRad/2,fun e he ↦ ?_⟩
  refine (hAll e he).congr fun n ↦ ?_
  have hEq (z : Δ n) : crossoverBulkShiftedScalarQuadratic (a n) (Z n z.2) z.1 (V n z.2) (u n z.2.1)=
      p' n z+c' n z+m' n z-d' n z-s n z := by
    let x := Z n z.2
    let y := V n z.2
    let U₀ := u n z.2.1
    let R (i : J[l n]) := z.1 i-ginibreRingRadialShift (fun _ ↦ a n) U₀ i
    let V₀ := crossoverCenterPhysicalAngular y
    let R₁ (i : J[l n]) := ((‖a n‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear y i
    let V₁ (i : J[l n]) := (-Complex.I) • y i
    let A (i : J[l n]) := ginibreSpecialActualBlocks
      (crossoverCenterPhysicalBackward x i) (crossoverCenterPhysicalForward x i)
    let L (i : J[l n]) := crossoverBulkPhysicalSpecialLinear (x ((finRotate (l n+1)).symm i)) (x i)
    let T' := ginibreRingScalarDeterminantTerms (a n) R R₁ V₀ V₁ A L
    have hRead : crossoverBulkShiftedScalarQuadratic (a n) x z.1 y U₀ =
      p' n z + crossoverBulkPhysicalCompactTrace (a n) R V₀ y A L +
        crossoverBulkPhysicalMixedTrace (a n) R V₀ y A x - d' n z -
        ((d₁ n z.1)*((G n)⁻¹*(∑ j,(T' j).linear))).trace :=
      crossoverBulkShiftedScalarQuadratic_eq_physicalTraceSplit (k:=k) (l:=l n) (a n) (hInv n) x z.1 y U₀
    have hC : crossoverBulkPhysicalCompactTrace (a n) R V₀ y A L=c' n z :=
      crossoverBulkPhysicalCompactTrace_eq_of_angular (k:=k) (l:=l n) (a n) (hInv n) R V₀
        (R₀ n z.2) (R₀ n z.2) y A L (A₀ n z.2) (A₀ n z.2) (hVH n z.2)
    have hM : crossoverBulkPhysicalMixedTrace (a n) R V₀ y A x=m' n z :=
      crossoverBulkPhysicalMixedTrace_eq_of_positive_angular (k:=k) (l:=l n) (a n) (hInv n) R V₀
        (R₀ n z.2) (R₀ n z.2) y A (A₀ n z.2) x (hVH n z.2)
    have hT (j : Fin 9) : (T' j).linear=(T n z.2 j).linear :=
      ginibreRingScalarDeterminantTerms_linear_eq_of_linear_fields (k:=k+1) (l:=l n)
        (a n) R (R₀ n z.2) R₁ V₀ (R₀ n z.2) V₁ A (A₀ n z.2) L j
    have hS : ((d₁ n z.1)*((G n)⁻¹*(∑ j,(T' j).linear))).trace=s n z := by
      change ((d₁ n z.1)*((G n)⁻¹*(∑ j,(T' j).linear))).trace=
        ((d₁ n z.1)*((G n)⁻¹*(∑ j,(T n z.2 j).linear))).trace
      exact congrArg (fun b ↦ ((d₁ n z.1)*((G n)⁻¹*b)).trace)
        (Finset.sum_congr rfl fun j _ ↦ hT j)
    exact hRead.trans (congrArg₂ (· - ·)
      (congrArg (· - d' n z) (congrArg₂ (· + ·) (congrArg (p' n z + ·) hC) hM)) hS)
  congr 1
  ext z
  change (e<‖p' n z+c' n z+m' n z-d' n z-s n z-(cPos+cCompact+0-cRad/2-0)‖) ↔
    e<‖crossoverBulkShiftedScalarQuadratic (a n) (Z n z.2) z.1 (V n z.2) (u n z.2.1)-(cPos+cCompact-cRad/2)‖
  rw [hEq,add_zero,sub_zero]

end NHBandPoisson
