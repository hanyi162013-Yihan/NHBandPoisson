module

public import PeriodicBands.BoundedLinearForms

/-! # A uniform affine-cancellation tail for bounded centered linear forms

A fixed Chernoff parameter absorbs the squared shift directly. This avoids
optimizing in the shift norm and treating a zero shift separately.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem bounded_linear_affine_cancellation_tail {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    {M : ℝ} (hM : 0 ≤ M) (hBound : ∀ i, ∀ᵐ x ∂μ i, |x| ≤ M)
    (hMean : ∀ i, (∫ x, x ∂μ i) = 0)
    (a : ι → ℝ) {u : ℝ} (hCoeff : (∑ i, a i ^ 2) ≤ u) (s : ℝ) :
    (Measure.pi μ).real {x : ι → ℝ | (∑ i, a i * x i) ≤ -(u + s) / 2} ≤
      Real.exp (-s / (4 * (M ^ 2 + 1))) := by
  let q := 1 / (2 * (M ^ 2 + 1))
  have hDen : 0 < 2 * (M ^ 2 + 1) := by positivity
  have hq : 0 < q := by dsimp only [q]; positivity
  have hMoment := bounded_centered_linear_form_mgf μ hM hBound hMean a (-q)
  have hMark := measure_le_le_exp_mul_mgf (μ := Measure.pi μ)
    (X := fun x : ι → ℝ => ∑ i, a i * x i) (-(u + s) / 2) (neg_nonpos.mpr hq.le) hMoment.1
  apply (hMark.trans (mul_le_mul_of_nonneg_left hMoment.2 (Real.exp_nonneg _))).trans
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hu : 0 ≤ u := (Finset.sum_nonneg (fun i _ => sq_nonneg (a i))).trans hCoeff
  have hqBound : M ^ 2 * q ≤ 1 := by
    dsimp only [q]
    rw [one_div, ← div_eq_mul_inv]
    apply (div_le_iff₀ hDen).mpr
    nlinarith [sq_nonneg M]
  have hScale := mul_le_mul_of_nonneg_left hCoeff (show (0 : ℝ) ≤ M ^ 2 * q ^ 2 / 2 by positivity)
  have hAbsorb := mul_le_mul_of_nonneg_right hqBound (mul_nonneg hq.le hu)
  have hIdentity : -q * s / 2 = -s / (4 * (M ^ 2 + 1)) := by
    dsimp only [q]
    field_simp
    <;> ring
  rw [← hIdentity]
  nlinarith

end PeriodicBands
