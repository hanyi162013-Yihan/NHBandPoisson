module

public import NHBandPoisson.ClippedFourthPowerEnvelope
public import NHBandPoisson.GaussianLipschitzExponentialMoment
public import Mathlib.MeasureTheory.Integral.Pi

/-! A Gaussian fourth power continued by its tangent has exponential
moment at most one plus a constant times its coefficient. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson

private theorem exp_sub_one_le_mul_exp (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  linarith only [h]

private theorem integrable_exp_abs_standardGaussian (t : ℝ) :
    Integrable (fun x ↦ Real.exp (t * |x|)) (gaussianReal 0 1) := by
  apply ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))).mono'
    (show Measurable (fun x : ℝ ↦ Real.exp (t * |x|)) from by fun_prop).aestronglyMeasurable
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hx, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem integrable_fourthPower_mul_exp_abs_standardGaussian :
    Integrable (fun x ↦ x ^ 4 * Real.exp |x|) (gaussianReal 0 1) := by
  let μ := gaussianReal 0 1
  have hPow : Integrable (fun x : ℝ ↦ (x ^ 4) ^ 2) μ := by
    simp only [← pow_mul]
    exact (memLp_id_gaussianReal 8 : MemLp id 8 μ).integrable_norm_pow'.congr
      (ae_of_all _ fun x ↦ by
        change ‖x‖ ^ 8 = x ^ (4 * 2)
        rw [Real.norm_eq_abs, show (8 : ℕ) = 2 * 4 by decide, pow_mul, sq_abs, ← pow_mul])
  have hExp : Integrable (fun x : ℝ ↦ (Real.exp |x|) ^ 2) μ := by
    simp only [pow_two, ← Real.exp_add, ← two_mul]
    exact integrable_exp_abs_standardGaussian 2
  have hA := (memLp_two_iff_integrable_sq (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 4) μ)).mpr hPow
  have hB := (memLp_two_iff_integrable_sq (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp |x|) μ)).mpr hExp
  exact hA.integrable_mul hB

theorem exists_integral_exp_clippedFourthPowerEnvelope_le (K : ℝ) (hK : 0 ≤ K) :
    ∃ D ≥ (0 : ℝ), ∀ {T b : ℝ}, 0 ≤ T → 0 ≤ b → 4 * b * T ^ 3 * K ≤ 1 →
      let μ := gaussianReal 0 1
      let f (x : ℝ) := Real.exp (b * clippedFourthPowerEnvelope T (K * x))
      Integrable f μ ∧ (∫ x, f x ∂μ) ≤ 1 + D * b := by
  let μ := gaussianReal 0 1
  let g (x : ℝ) := x ^ 4 * Real.exp |x|
  let D := K ^ 4 * ∫ x, g x ∂μ
  have hg₀ (x : ℝ) : 0 ≤ g x := by unfold g; positivity
  refine ⟨D, mul_nonneg (pow_nonneg hK _) (integral_nonneg hg₀), ?_⟩
  intro T b hT hb hSmall μ' f
  let A (x : ℝ) := b * clippedFourthPowerEnvelope T (K * x)
  have hA : Measurable A := ((continuous_clippedFourthPowerEnvelope T).comp (by fun_prop)).measurable.const_mul b
  have hA₀ (x : ℝ) : 0 ≤ A x := mul_nonneg hb (clippedFourthPowerEnvelope_nonneg hT _)
  have hAp (x : ℝ) : A x ≤ b * K ^ 4 * x ^ 4 := by
    have h := mul_le_mul_of_nonneg_left (clippedFourthPowerEnvelope_le_fourthPower hT (K * x)) hb
    simpa only [A, mul_pow, mul_assoc] using h
  have hAL (x : ℝ) : A x ≤ |x| := by
    have h := mul_le_mul_of_nonneg_left (clippedFourthPowerEnvelope_le_linear hT (K * x)) hb
    rw [abs_mul, abs_of_nonneg hK] at h
    exact h.trans ((show b * (4 * T ^ 3 * (K * |x|)) = (4 * b * T ^ 3 * K) * |x| by ring).le.trans
      ((mul_le_mul_of_nonneg_right hSmall (abs_nonneg _)).trans_eq (one_mul _)))
  have hPoint (x : ℝ) : f x ≤ 1 + (b * K ^ 4) * g x := by
    have h := (exp_sub_one_le_mul_exp (A x)).trans
      (mul_le_mul (hAp x) (Real.exp_le_exp.mpr (hAL x)) (Real.exp_pos _).le (by positivity))
    change f x - 1 ≤ _ at h
    unfold g
    linarith only [h]
  have hGI : Integrable g μ := integrable_fourthPower_mul_exp_abs_standardGaussian
  have hBound : Integrable (fun x ↦ 1 + (b * K ^ 4) * g x) μ :=
    (integrable_const _).add (hGI.const_mul _)
  have hI : Integrable f μ := hBound.mono' hA.exp.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hPoint x)
  refine ⟨hI, (integral_mono hI hBound hPoint).trans_eq ?_⟩
  rw [integral_add (integrable_const _) (hGI.const_mul _), integral_const_mul, integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  unfold D
  ring

end NHBandPoisson
