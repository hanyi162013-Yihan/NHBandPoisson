module

public import NHBandPoisson.CrossoverBulkPhysicalRadialMixedLimit
public import NHBandPoisson.CrossoverBulkTraceProbability

/-! Integrability of the mixed radial trace follows from the
independent Wishart and nonradial entry moments. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory
open scoped BigOperators Topology Kronecker Fin.CommRing Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Block" => GinibreSpecialLinearBlocks M
local notation "J[" l "]" => Fin (l+1)

private theorem integrable_crossoverComplex_of_components
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) (f : Ω→ℂ)
    (hR : Integrable (fun x ↦ (f x).re) ν) (hI : Integrable (fun x ↦ (f x).im) ν) :
    Integrable f ν :=
  ((hR.ofReal (𝕜:=ℂ)).add ((hI.ofReal (𝕜:=ℂ)).mul_const Complex.I)).congr
    (ae_of_all _ fun x ↦ Complex.re_add_im (f x))

set_option maxHeartbeats 6300000 in
theorem integrable_crossoverBulkRadialMixedTrace_physical
    {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (a : ℂ) (ha : ‖a‖≤1) (hA : IsUnit (ginibreFlatAugmentedSiteEdge (l+1) a).det) (r : ℕ)
    (R V Y : Ω→J[l]→M) (A : Ω→J[l]→Block) (x : Ω→J[l]→X)
    (hY : Measurable Y) (hx : Measurable x) (hHerm : ∀ z i,(Y z i).IsHermitian)
    (hX₂ : Integrable (fun z ↦ ∑ i,‖x z i‖^2) ν) (hY₂ : Integrable (fun z ↦ ∑ i,‖Y z i‖^2) ν) :
    let W := ((r+1:ℕ):ℝ)
    let μ := Measure.pi (fun _ : J[l] ↦ ginibreScaledWishartLaw W (r+1) (k+1))
    let G := ginibreFlatAugmentedSiteEdge (l+1) a ⊗ₖ (1:P)
    let B (z : Ω) (i : J[l]) := crossoverBulkPhysicalSpecialLinear
      (x z ((finRotate (l+1)).symm i)) (x z i)
    let T (z : Ω) := ginibreRingScalarDeterminantTerms a (R z)
      (fun i ↦ ((‖a‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear (Y z) i)
      (V z) (fun i ↦ (-Complex.I) • Y z i) (A z) (B z)
    Integrable (fun z ↦ (((G⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ z.1 i-1)))*
      (G⁻¹*(∑ c,(T z.2 c).linear))).trace) (μ.prod ν) := by
  intro W μ G B T
  let η := ginibreScaledWishartLaw W (r+1) (k+1)
  let : IsProbabilityMeasure η := isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (r+1)
  let : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : J[l] ↦ η))
  let H (c : Fin 9) (i : J[l]) (z : Ω) := crossoverFlavorPartialTrace ((T z c).linearTensor i)
  obtain ⟨C,_,hC⟩ := exists_memLp_and_integral_sq_crossoverBulkPhysicalMixedPartialTrace_le (k:=k)
  have hE (c : Fin 9) (i : J[l]) (s t : F) : Integrable (fun z ↦ H c i z s t) ν := by
    have hb (b : Bool) := (hC l a ha ν R V Y A x hY hx hHerm hX₂ hY₂ c s t b).1 i
    exact integrable_crossoverComplex_of_components ν _ ((hb false).integrable (by norm_num))
      ((hb true).integrable (by norm_num))
  have hS (s t : F) : Integrable (fun σ : M ↦ (σ-1) s t) η :=
    integrable_crossoverComplex_of_components η _
      (integrable_and_integral_crossoverWishartCenteredEntry_moments r false s t).1
      (integrable_and_integral_crossoverWishartCenteredEntry_moments r true s t).1
  have hPair (c : Fin 9) (j : J[l]) :
      Integrable (fun z ↦ ∑ i,((z.1 i-1)*H c (i+j) z.2).trace) (μ.prod ν) := by
    apply integrable_finsetSum
    intro i _
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply]
    exact integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun t _ ↦
      ((measurePreserving_eval (fun _ : J[l] ↦ η) i).integrable_comp_of_integrable (hS s t)).mul_prod (hE c (i+j) t s)
  let K := crossoverRankOneRegularTraceLagCoefficient l a 0
  have hSum : Integrable (fun z ↦ ∑ c,∑ j : J[l],K c j*(∑ i,((z.1 i-1)*H c (i+j) z.2).trace))
      (μ.prod ν) := integrable_finsetSum _ fun c _ ↦ integrable_finsetSum _ fun j _ ↦ (hPair c j).const_mul _
  refine hSum.congr (ae_of_all _ fun z ↦ ?_)
  exact (trace_crossoverBulkRadialLinearPatch_mul_scalar_linear a hA (R z.2) _ (V z.2) _
    (fun i ↦ z.1 i-1) (A z.2) (B z.2)).symm

set_option maxHeartbeats 7500000 in
theorem tendsto_measureReal_crossoverBulkRadialMixedTrace_physical
    {δ : ℝ} (hδ : 0<δ) (a : ℕ→ℂ) (hDisk : ∀ n,‖a n‖≤1)
    (hBulk : ∀ᶠ n in atTop,δ≤1-‖a n‖^2)
    (r l : ℕ→ℕ) (hr : Tendsto r atTop atTop) (hl : Tendsto l atTop atTop)
    {Ω : ℕ→Type*} [∀ n,MeasurableSpace (Ω n)] (ν : ∀ n,Measure (Ω n))
    [∀ n,IsProbabilityMeasure (ν n)]
    (R V Y : ∀ n,Ω n→J[l n]→M) (A : ∀ n,Ω n→J[l n]→Block)
    (x : ∀ n,Ω n→J[l n]→X)
    (hY : ∀ n,Measurable (Y n)) (hx : ∀ n,Measurable (x n))
    (hHerm : ∀ n z i,(Y n z i).IsHermitian)
    (hX₂ : ∀ n,Integrable (fun z ↦ ∑ i,‖x n z i‖^2) (ν n))
    (hY₂ : ∀ n,Integrable (fun z ↦ ∑ i,‖Y n z i‖^2) (ν n))
    {B : ℝ} (hEnergy : ∀ᶠ n in atTop,
      (∫ z,∑ i,‖x n z i‖^2 ∂ν n)+(∫ z,∑ i,‖Y n z i‖^2 ∂ν n)≤B) :
    let W (n : ℕ) := ((r n+1:ℕ):ℝ)
    let μ (n : ℕ) := Measure.pi (fun _ : J[l n] ↦ ginibreScaledWishartLaw (W n) (r n+1) (k+1))
    let G (n : ℕ) := ginibreFlatAugmentedSiteEdge (l n+1) (a n) ⊗ₖ (1:P)
    let R₁ (n : ℕ) (z : Ω n) (i : J[l n]) := ((‖a n‖^2:ℝ):ℂ) • crossoverBulkScalarAngularLinear (Y n z) i
    let V₁ (n : ℕ) (z : Ω n) (i : J[l n]) := (-Complex.I) • Y n z i
    let L (n : ℕ) (z : Ω n) (i : J[l n]) := crossoverBulkPhysicalSpecialLinear
      (x n z ((finRotate (l n+1)).symm i)) (x n z i)
    let T (n : ℕ) (z : Ω n) := ginibreRingScalarDeterminantTerms
      (a n) (R n z) (R₁ n z) (V n z) (V₁ n z) (A n z) (L n z)
    ∀ e>0,Tendsto (fun n ↦ ((μ n).prod (ν n)).real {z | e<‖(((G n)⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ z.1 i-1))*
      ((G n)⁻¹*(∑ c,(T n z.2 c).linear))).trace‖}) atTop (𝓝 0) := by
  intro W μ G R₁ V₁ L T
  let η n := ginibreScaledWishartLaw (W n) (r n+1) (k+1)
  let : ∀ n,IsProbabilityMeasure (η n) := fun n ↦ isProbabilityMeasure_ginibreScaledWishartLaw_self (k+1) (r n+1)
  let : ∀ n,IsProbabilityMeasure (μ n) := fun n ↦ inferInstanceAs
    (IsProbabilityMeasure (Measure.pi fun _ : J[l n] ↦ η n))
  let ρ n := (μ n).prod (ν n)
  let : ∀ n,IsProbabilityMeasure (ρ n) := fun n ↦ inferInstanceAs (IsProbabilityMeasure ((μ n).prod (ν n)))
  let H n (z : (J[l n]→M)×Ω n) := (((G n)⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ z.1 i-1))*
    ((G n)⁻¹*(∑ c,(T n z.2 c).linear))).trace
  have hMean : Tendsto (fun n ↦ ∫ z,‖H n z‖ ∂ρ n) atTop (𝓝 0) :=
    tendsto_integral_norm_crossoverBulkRadialMixedTrace_physical (k:=k)
      hδ a hDisk hBulk r l hr hl ν R V Y A x hY hx hHerm hX₂ hY₂ hEnergy
  refine tendsto_measureReal_norm_of_tendsto_integral_norm ρ H ?_ hMean
  filter_upwards [hBulk] with n hn
  have hInv := (isUnit_det_and_l2_norm_inv_ginibreFlatAugmentedSiteEdge_le (l n) (a n) hδ hn).1
  exact (integrable_crossoverBulkRadialMixedTrace_physical (k:=k) (l:=l n) (ν n) (a n) (hDisk n)
    hInv (r n) (R n) (V n) (Y n) (A n) (x n) (hY n) (hx n) (hHerm n) (hX₂ n) (hY₂ n)).norm

end NHBandPoisson
