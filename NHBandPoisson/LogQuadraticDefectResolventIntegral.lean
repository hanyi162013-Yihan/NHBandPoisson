module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! The logarithmic quadratic defect is the integral of a weighted
linear resolvent. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

theorem intervalIntegrable_and_integral_two_mul_weighted_resolvent
    {u x w : ℝ} (hu : 0 ≤ u) (hx : 0 < x) :
    let F (t : ℝ) := 2*t*w/(1+2*t*x)
    IntervalIntegrable F volume 0 u ∧
      (∫ t in 0..u, F t) = (w/x^2)*(u*x-Real.log (1+2*u*x)/2) := by
  intro F
  let J (t : ℝ) := (w/x^2)*(t*x-Real.log (1+2*t*x)/2)
  have hp (t : ℝ) (ht : t ∈ Icc 0 u) : 0 < 1+2*t*x := by
    have ht₀ := ht.1
    positivity
  have hC : ContinuousOn F (Icc 0 u) := by
    unfold F
    exact (show Continuous (fun t : ℝ ↦ 2*t*w) by fun_prop).continuousOn.div
      (by fun_prop) fun t ht ↦ (hp t ht).ne'
  have hI : IntervalIntegrable F volume 0 u := hC.intervalIntegrable_of_Icc hu
  have hD (t : ℝ) (ht : t ∈ Icc 0 u) : HasDerivAt J (F t) t := by
    have hφ : HasDerivAt (fun y : ℝ ↦ 1+2*y*x) (2*x) t := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id' t).const_mul 2).mul_const x).const_add 1
    have hL := (Real.hasDerivAt_log (hp t ht).ne').comp t hφ
    have h := (((hasDerivAt_id' t).mul_const x).sub (hL.div_const 2)).const_mul (w/x^2)
    convert h using 1
    · funext s
      rfl
    · unfold F
      field_simp [(hp t ht).ne',hx.ne']
      ring
  refine ⟨hI,?_⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hD t (Ioo_subset_Icc_self ht)) hI
  simpa only [J,mul_zero,zero_mul,add_zero,Real.log_one,zero_div,sub_zero] using h

theorem two_mul_weighted_resolvent_bounds {u x w t : ℝ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (ht : t ∈ Icc 0 u) :
    0 ≤ 2*t*w/(1+2*t*x) ∧ 2*t*w/(1+2*t*x) ≤ 2*u*w := by
  have h₁ : 1 ≤ 1+2*t*x := le_add_of_nonneg_right (by positivity [ht.1])
  have hB : 0 ≤ 2*t*w := by positivity [ht.1]
  exact ⟨div_nonneg hB (zero_le_one.trans h₁),
    (div_le_self hB h₁).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht.2 (by norm_num)) hw)⟩

end NHBandPoisson
