module

public import PeriodicBands.BoundedRealProjectionSmallBall

/-! # Affine quadratic small balls from a variance floor and a shift budget

The shift is represented by a linear coefficient vector whose squared norm
is at most its nonnegative constant energy. This form applies directly to
the real Gram matrix of a complex operator.
-/

@[expose] public section
noncomputable section
open MeasureTheory Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem bounded_affine_quadratic_smallBall {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    {v : ℝ} (hv : 0 < v) (hVariance : ∀ i, v ≤ ∫ y, y ^ 2 ∂μ i)
    (H : Matrix ι ι ℝ) (hH : H.PosSemidef) (hCap : (1 - H).PosSemidef)
    (a : ι → ℝ) (u : ℝ) (hCoeff : (∑ i, a i ^ 2) ≤ u) :
    (Measure.pi μ).real {x : ι → ℝ |
      x ⬝ᵥ (H *ᵥ x) + 2 * (∑ i, a i * x i) + u ≤ (v / 4) * H.trace} ≤
      2 * Real.exp (-realProjectionFailureRate M v * H.trace) := by
  let r := H.trace
  let E : Set (ι → ℝ) := {x | x ⬝ᵥ (H *ᵥ x) ≤ (v / 2) * r}
  let L : Set (ι → ℝ) := {x | (∑ i, a i * x i) ≤ -(u + (v / 4) * r) / 2}
  have hTrace : 0 ≤ r := hH.trace_nonneg
  have hEnergy : (Measure.pi μ).real E ≤ Real.exp (-(quadraticLowerTailParameter M v * v / 4) * r) :=
    bounded_quadratic_energy_lower_tail μ hM hBound hMean hv hVariance H hH hCap
  have hLinear : (Measure.pi μ).real L ≤ Real.exp (-((v / 4) * r) / (4 * (M ^ 2 + 1))) :=
    bounded_linear_affine_cancellation_tail μ hM hBound hMean a hCoeff ((v / 4) * r)
  have hSub : {x : ι → ℝ | x ⬝ᵥ (H *ᵥ x) + 2 * (∑ i, a i * x i) + u ≤ (v / 4) * r} ⊆ E ∪ L := by
    intro x hx
    by_cases hE : x ∈ E
    · exact Or.inl hE
    · right
      change (∑ i, a i * x i) ≤ _
      change ¬ x ⬝ᵥ (H *ᵥ x) ≤ (v / 2) * r at hE
      change x ⬝ᵥ (H *ᵥ x) + 2 * (∑ i, a i * x i) + u ≤ _ at hx
      linarith [lt_of_not_ge hE]
  have hRate1 : realProjectionFailureRate M v ≤ quadraticLowerTailParameter M v * v / 4 := min_le_left _ _
  have hRate2 : realProjectionFailureRate M v ≤ v / (16 * (M ^ 2 + 1)) := min_le_right _ _
  have hEnergy' : (Measure.pi μ).real E ≤ Real.exp (-realProjectionFailureRate M v * r) := by
    apply hEnergy.trans
    apply Real.exp_le_exp.mpr
    have hScale := mul_le_mul_of_nonneg_right hRate1 hTrace
    linarith
  have hLinear' : (Measure.pi μ).real L ≤ Real.exp (-realProjectionFailureRate M v * r) := by
    apply hLinear.trans
    apply Real.exp_le_exp.mpr
    have hScale := mul_le_mul_of_nonneg_right hRate2 hTrace
    have hIdentity : -((v / 4) * r) / (4 * (M ^ 2 + 1)) = -(v / (16 * (M ^ 2 + 1))) * r := by field_simp <;> ring
    rw [hIdentity]
    linarith
  calc
    _ ≤ (Measure.pi μ).real (E ∪ L) := measureReal_mono (h₂ := measure_ne_top _ _) hSub
    _ ≤ (Measure.pi μ).real E + (Measure.pi μ).real L := measureReal_union_le E L
    _ ≤ _ := by linarith

end PeriodicBands
