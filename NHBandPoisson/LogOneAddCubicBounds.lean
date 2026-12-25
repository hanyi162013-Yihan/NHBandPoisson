module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The quadratic approximation to log(1+x) has a positive cubic
remainder, with explicit bounds on the nonnegative half-line. -/

@[expose] public section

open MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

theorem integral_pow_div_one_add_bounds (p : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    x^(p+1)/(((p:ℝ)+1)*(1+x)) ≤ (∫ t : ℝ in 0..x, t^p/(1+t)) ∧
      (∫ t : ℝ in 0..x, t^p/(1+t)) ≤ x^(p+1)/((p:ℝ)+1) := by
  let K (t : ℝ) := t^p/(1+t)
  have hC : ContinuousOn K (Icc 0 x) := by
    unfold K
    refine (continuous_id.pow p).continuousOn.div (by fun_prop) fun t ht ↦ ?_
    linarith [ht.1]
  have hI : IntervalIntegrable K volume 0 x := hC.intervalIntegrable_of_Icc hx
  have hJ : IntervalIntegrable (fun t : ℝ ↦ t^p) volume 0 x :=
    (continuous_id.pow p).intervalIntegrable _ _
  have hP : (∫ t : ℝ in 0..x, t^p) = x^(p+1)/((p:ℝ)+1) := by
    rw [integral_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  constructor
  · have h := intervalIntegral.integral_mono_on hx
      (hJ.div_const (1+x)) hI (fun t ht ↦ by
        change t^p/(1+x) ≤ t^p/(1+t)
        exact div_le_div_of_nonneg_left (pow_nonneg ht.1 _) (by linarith [ht.1]) (by linarith [ht.2]))
    rw [intervalIntegral.integral_div, hP, div_div] at h
    exact h
  · have h := intervalIntegral.integral_mono_on hx hI hJ (fun t ht ↦ by
      change t^p/(1+t) ≤ t^p
      exact (div_le_div_of_nonneg_left (pow_nonneg ht.1 _) zero_lt_one
        (by linarith [ht.1])).trans_eq (div_one _))
    rwa [hP] at h

theorem log_one_add_cubic_defect_bounds {x : ℝ} (hx : 0 ≤ x) :
    x^3/(3*(1+x)) ≤ x^2/2 - x + Real.log (1+x) ∧
      x^2/2 - x + Real.log (1+x) ≤ x^3/3 := by
  let F (t : ℝ) := t^2/2 - t + Real.log (1+t)
  let K (t : ℝ) := t^2/(1+t)
  have hF (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt F (K t) t := by
    have hp : 0 < 1+t := by linarith [ht.1]
    have hL := (Real.hasDerivAt_log hp.ne').comp t ((hasDerivAt_id' t).const_add 1)
    have h := (((hasDerivAt_pow 2 t).div_const 2).sub (hasDerivAt_id' t)).add hL
    convert h using 1
    · funext u; rfl
    · unfold K
      field_simp [hp.ne']
      ring
  have hC : ContinuousOn K (Icc 0 x) := by
    unfold K
    refine (continuous_id.pow 2).continuousOn.div (by fun_prop) fun t ht ↦ ?_
    linarith [ht.1]
  have hI : IntervalIntegrable K volume 0 x := hC.intervalIntegrable_of_Icc hx
  have he : x^2/2 - x + Real.log (1+x) = ∫ t in 0..x, K t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hF t (Ioo_subset_Icc_self ht)) hI
    simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_self, add_zero, Real.log_one, sub_zero] at h
    exact h.symm
  rw [he]
  simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (2:ℝ)+1=3 by norm_num] using
    integral_pow_div_one_add_bounds 2 hx

theorem log_one_add_quartic_defect_bounds {x : ℝ} (hx : 0 ≤ x) :
    x^4/(4*(1+x)) ≤ x^3/3-x^2/2+x-Real.log (1+x) ∧
      x^3/3-x^2/2+x-Real.log (1+x) ≤ x^4/4 := by
  let F (t : ℝ) := t^3/3-t^2/2+t-Real.log (1+t)
  let K (t : ℝ) := t^3/(1+t)
  have hD (t : ℝ) (ht : t ∈ Icc 0 x) : HasDerivAt F (K t) t := by
    have hp : 0 < 1+t := by linarith [ht.1]
    have hL := (Real.hasDerivAt_log hp.ne').comp t ((hasDerivAt_id' t).const_add 1)
    have hp₀ := ((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_pow 2 t).div_const 2)
    have h := (hp₀.add (hasDerivAt_id' t)).sub hL
    convert h using 1
    · funext y; rfl
    · unfold K
      field_simp [hp.ne']
      ring
  have hC : ContinuousOn K (Icc 0 x) := by
    unfold K
    refine (continuous_id.pow 3).continuousOn.div (by fun_prop) fun t ht ↦ ?_
    linarith [ht.1]
  have hI : IntervalIntegrable K volume 0 x := hC.intervalIntegrable_of_Icc hx
  have he : x^3/3-x^2/2+x-Real.log (1+x) = ∫ t in 0..x, K t := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hD t (Ioo_subset_Icc_self ht)) hI
    simpa [F] using h.symm
  rw [he]
  simpa only [Nat.reduceAdd, Nat.cast_ofNat, show (3:ℝ)+1=4 by norm_num] using
    integral_pow_div_one_add_bounds 3 hx

end NHBandPoisson
