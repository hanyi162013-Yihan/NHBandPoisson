module

public import NHBandPoisson.UnitExponentialLogVariance
public import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! Polynomially tilted logarithmic moments of the unit exponential
are integrable, with first logarithmic moments given by harmonic numbers. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem unitExpMeasure_eq_restrict_withDensity :
    expMeasure 1 = ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (Real.exp (-x))) := by
  rw [← withDensity_indicator measurableSet_Ioi]
  change (volume : Measure ℝ).withDensity (exponentialPDF 1) = _
  apply withDensity_congr_ae
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h0] with x hx
  by_cases h : 0 < x
  · have hs : x ∈ Ioi (0 : ℝ) := h
    rw [indicator_of_mem hs, exponentialPDF_of_nonneg h.le, one_mul, one_mul]
  · have hs : x ∉ Ioi (0 : ℝ) := h
    rw [indicator_of_notMem hs, exponentialPDF_of_neg (lt_of_le_of_ne (le_of_not_gt h) hx)]

theorem integral_unitExp_eq_Ioi (f : ℝ → ℝ) :
    (∫ x, f x ∂expMeasure 1) = ∫ x in Ioi (0 : ℝ), f x * Real.exp (-x) := by
  have hM : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) :=
    ENNReal.measurable_ofReal.comp measurable_id.neg.exp
  rw [unitExpMeasure_eq_restrict_withDensity,
    integral_withDensity_eq_integral_toReal_smul hM (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, mul_comm]

theorem integrable_unitExp_iff_integrableOn_Ioi (f : ℝ → ℝ) :
    Integrable f (expMeasure 1) ↔ IntegrableOn (fun x ↦ f x * Real.exp (-x)) (Ioi (0 : ℝ)) := by
  have hM : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) :=
    ENNReal.measurable_ofReal.comp measurable_id.neg.exp
  rw [unitExpMeasure_eq_restrict_withDensity,
    integrable_withDensity_iff_integrable_smul' hM (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul, IntegrableOn, mul_comm]

theorem integrable_unitExp_pow_mul_log_sq (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * (Real.log x) ^ 2) (expMeasure 1) := by
  have hLog : Integrable (fun x : ℝ ↦ (Real.log x) ^ 2) (expMeasure 1) :=
    (memLp_two_iff_integrable_sq Real.measurable_log.aestronglyMeasurable).mp memLp_unitExp_log_two
  have hM : Measurable (fun x : ℝ ↦ x ^ n * (Real.log x) ^ 2) :=
    (measurable_id.pow_const _).mul (Real.measurable_log.pow_const _)
  refine (hLog.add (integrable_unitExp_pow (n + 2))).mono' hM.aestronglyMeasurable ?_
  filter_upwards [ae_unitExp_pos] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.le _) (sq_nonneg _))]
  by_cases h : x ≤ 1
  · have hB := mul_le_of_le_one_left (sq_nonneg (Real.log x)) (pow_le_one₀ hx.le h (n := n))
    exact hB.trans (le_add_of_nonneg_right (pow_nonneg hx.le _))
  · have h₁ : 1 ≤ x := (lt_of_not_ge h).le
    have hLog₀ : 0 ≤ Real.log x := Real.log_nonneg h₁
    have hLog₁ : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hx).trans (by linarith)
    calc
      _ ≤ x ^ n * x ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hLog₀ hLog₁ 2) (pow_nonneg hx.le _)
      _ = x ^ (n + 2) := (pow_add x n 2).symm
      _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)

theorem integrable_unitExp_pow_mul_log (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.log x) (expMeasure 1) := by
  have hM : Measurable (fun x : ℝ ↦ x ^ n * Real.log x) :=
    (measurable_id.pow_const _).mul Real.measurable_log
  refine ((integrable_unitExp_pow n).add (integrable_unitExp_pow_mul_log_sq n)).mono'
    hM.aestronglyMeasurable ?_
  filter_upwards [ae_unitExp_nonneg] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx _)]
  change x ^ n * |Real.log x| ≤ x ^ n + x ^ n * Real.log x ^ 2
  calc
    _ ≤ x ^ n * (1 + Real.log x ^ 2) := mul_le_mul_of_nonneg_left
      (by nlinarith [sq_abs (Real.log x), sq_nonneg (|Real.log x| - 1), abs_nonneg (Real.log x)])
      (pow_nonneg hx _)
    _ = _ := by rw [mul_add, mul_one]

theorem integral_unitExp_pow_mul_log (n : ℕ) :
    (∫ x : ℝ, x ^ n * Real.log x ∂expMeasure 1) =
      (n.factorial : ℝ) * ((harmonic n : ℝ) - Real.eulerMascheroniConstant) := by
  have h := (Real.hasDerivAt_Gamma_of_pos (s := (n : ℝ) + 1) (by positivity)).deriv
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [integral_unitExp_eq_Ioi]
  simp_rw [mul_assoc]
  have h' := h.symm.trans (Real.deriv_Gamma_nat n)
  simpa only [sub_eq_add_neg, add_comm] using h'

theorem integral_unitExp_log :
    (∫ x : ℝ, Real.log x ∂expMeasure 1) = -Real.eulerMascheroniConstant := by
  simpa only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, harmonic_zero, Rat.cast_zero, zero_sub]
    using integral_unitExp_pow_mul_log 0

theorem integral_unitExp_log_sq :
    (∫ x : ℝ, Real.log x ^ 2 ∂expMeasure 1) =
      Real.pi ^ 2 / 6 + Real.eulerMascheroniConstant ^ 2 := by
  have h := variance_eq_sub memLp_unitExp_log_two
  change variance Real.log (expMeasure 1) =
    (∫ x : ℝ, Real.log x ^ 2 ∂expMeasure 1) - (∫ x : ℝ, Real.log x ∂expMeasure 1) ^ 2 at h
  rw [variance_unitExp_log, integral_unitExp_log, neg_sq] at h
  linarith

end NHBandPoisson
