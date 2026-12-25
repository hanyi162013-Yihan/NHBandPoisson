module

public import NHBandPoisson.CrossoverBulkRadialMixedEnergy
public import NHBandPoisson.CrossoverBulkRadialMixedLimit

/-! The physical radial mixed trace vanishes without separate hypotheses
on each partial trace, as the total coordinate and compact energies suffice. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Topology Kronecker Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => Matrix (F×F) (F×F) ℂ
local notation "X" => HermitianMatrixCoordinates (k+1)
local notation "Block" => GinibreSpecialLinearBlocks M
local notation "J[" l "]" => Fin (l+1)

set_option maxHeartbeats 6000000 in
theorem tendsto_integral_norm_crossoverBulkRadialMixedTrace_physical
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
    Tendsto (fun n ↦ ∫ z,‖(((G n)⁻¹*crossoverBulkRadialLinearPatch (fun i ↦ z.1 i-1))*
      ((G n)⁻¹*(∑ c,(T n z.2 c).linear))).trace‖ ∂(μ n).prod (ν n)) atTop (𝓝 0) := by
  intro W μ G R₁ V₁ L T
  obtain ⟨C,hC,hBound⟩ := exists_memLp_and_integral_sq_crossoverBulkPhysicalMixedPartialTrace_le (k:=k)
  have h (n : ℕ) := hBound (l n) (a n) (hDisk n) (ν n) (R n) (V n) (Y n) (A n) (x n)
    (hY n) (hx n) (hHerm n) (hX₂ n) (hY₂ n)
  refine tendsto_integral_norm_crossoverBulkRadialMixedTrace hδ a hBulk r l hr hl ν R R₁ V V₁ A L
    (B:=C*B) (fun n c i s t b ↦ (h n c s t b).1 i) ?_
  filter_upwards [hEnergy] with n hn c s t b
  exact (h n c s t b).2.trans (mul_le_mul_of_nonneg_left hn hC)

end NHBandPoisson
