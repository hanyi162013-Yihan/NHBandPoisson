module

public import NHBandPoisson.PoissonProbeLogMean
public import NHBandPoisson.PoissonProbePinMean

/-! Logarithmic quotient bound in Section 7.2, Step 3. The common
parallel component of the two derivatives cancels. All formulas use
total division, including on the exceptional zero denominator. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

variable {J : Type*} [Fintype J]

def probeDerivativeRatio (x y g h : ℂ) := g / y - x * h / y ^ 2

theorem probeDerivativeRatio_eq (x y g h k : ℂ) :
    probeDerivativeRatio x y (g - k*x) (h - k*y) = (g*y - x*h) / y ^ 2 := by
  by_cases hy : y = 0
  · simp [hy,probeDerivativeRatio]
  unfold probeDerivativeRatio
  field_simp
  ring

theorem poissonProbeLog_le_shift (x : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    poissonProbeLog x ≤ s + Real.exp (-s) * ‖x‖ := by
  by_cases h : ‖x‖ ≤ 1
  · rw [poissonProbeLog,max_eq_left h,Real.log_one]
    positivity
  have hx := zero_lt_one.trans (not_le.mp h)
  have hl := Real.log_le_sub_one_of_pos (mul_pos (Real.exp_pos (-s)) hx)
  rw [Real.log_mul (Real.exp_pos _).ne' hx.ne',Real.log_exp] at hl
  rw [poissonProbeLog,max_eq_right (le_of_not_ge h)]
  linarith

private theorem probeLog_mul_le (x y : ℂ) :
    poissonProbeLog (x*y) ≤ poissonProbeLog x + poissonProbeLog y := by
  unfold poissonProbeLog
  rw [← Real.log_mul (by positivity) (by positivity),norm_mul]
  apply Real.log_le_log (by positivity)
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))

private theorem probeLog_sub_le (x y : ℂ) :
    poissonProbeLog (x-y) ≤ 1 + poissonProbeLog x + poissonProbeLog y := by
  let a := max 1 ‖x‖
  let b := max 1 ‖y‖
  have ha : 1 ≤ a := le_max_left _ _
  have hb : 1 ≤ b := le_max_left _ _
  have hx : ‖x‖ ≤ a*b := (le_max_right _ _).trans (le_mul_of_one_le_right
    (zero_le_one.trans ha) hb)
  have hy : ‖y‖ ≤ a*b := (le_max_right _ _).trans (le_mul_of_one_le_left
    (zero_le_one.trans hb) ha)
  have h : max 1 ‖x-y‖ ≤ 2 * (a*b) :=
    max_le (by linarith [one_le_mul_of_one_le_of_one_le ha hb])
      ((norm_sub_le _ _).trans (by linarith))
  refine (Real.log_le_log (by positivity) h).trans ?_
  have h₁ : 0 < a := zero_lt_one.trans_le ha
  have h₂ : 0 < b := zero_lt_one.trans_le hb
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul h₁.ne' h₂.ne']
  change _ ≤ 1 + Real.log a + Real.log b
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem probeDerivativeRatio_log_le (x y g h : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    poissonProbeLog (probeDerivativeRatio x y g h) ≤
      (1 + 2 * s + ‖x‖ + Real.exp (-s) * ‖g‖) +
      (Real.exp (-s) * ‖h‖ + 3 * poissonProbeLog y⁻¹) := by
  rw [probeDerivativeRatio,div_eq_mul_inv,div_eq_mul_inv,← inv_pow,sq]
  refine (probeLog_sub_le _ _).trans ?_
  have hx := poissonProbeLog_le_shift x (le_refl 0)
  simp only [neg_zero,Real.exp_zero,one_mul,zero_add] at hx
  linarith only [hx,poissonProbeLog_le_shift g hs,poissonProbeLog_le_shift h hs,
    probeLog_mul_le g y⁻¹,probeLog_mul_le (x*h) (y⁻¹*y⁻¹),probeLog_mul_le x h,
    probeLog_mul_le y⁻¹ y⁻¹]

theorem ofReal_poissonProbeLog_inv (y : ℂ) :
    ENNReal.ofReal (poissonProbeLog y⁻¹) = negativeLogNorm y := by
  unfold poissonProbeLog negativeLogNorm
  rw [norm_inv,← Real.log_inv]
  rcases le_total ‖y‖⁻¹ 1 with h|h
  · rw [max_eq_left h,Real.log_one,ENNReal.ofReal_zero,
      ENNReal.ofReal_of_nonpos (Real.log_nonpos (by positivity) h)]
  rw [max_eq_right h]

end NHBandPoisson

