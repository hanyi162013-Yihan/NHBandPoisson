module

public import NHBandPoisson.GrowingDensityBetaMomentDerivative

/-! The two Beta branch integrals are positive and their relative
derivatives are bounded by the width. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped Interval

namespace NHBandPoisson

private def pinBetaBranchIntegrand (n a : ℕ) (complement : Bool) (t u : ℝ) : ℝ :=
  growingDensityPinBeta n u*u^a*(if complement then 1-u else 1)*Real.exp (((n:ℝ)+2)*t*u)

private theorem continuous_pinBetaBranchIntegrand (n a : ℕ) (b : Bool) (t : ℝ) :
    Continuous (pinBetaBranchIntegrand n a b t) := by
  change Continuous (fun u : ℝ ↦ pinBetaBranchIntegrand n a b t u)
  cases b <;> simp [pinBetaBranchIntegrand,growingDensityPinBeta] <;> fun_prop

private theorem pinBetaBranchIntegrand_nonneg (n a : ℕ) (b : Bool) (t : ℝ) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) : 0 ≤ pinBetaBranchIntegrand n a b t u := by
  have hL : 0 ≤ u := hu.1
  have hR : 0 ≤ 1-u := sub_nonneg.mpr hu.2
  unfold pinBetaBranchIntegrand growingDensityPinBeta
  split <;> positivity

private theorem growingDensityPinBetaMoment_eq_false_integral (n a : ℕ) (t : ℝ) :
    growingDensityPinBetaMoment n a t = ∫ u in (0:ℝ)..1, pinBetaBranchIntegrand n a false t u := by
  simp [growingDensityPinBetaMoment,pinBetaBranchIntegrand]

private theorem growingDensityPinBetaMoment_sub_succ_eq_integral (n a : ℕ) (t : ℝ) :
    growingDensityPinBetaMoment n a t-growingDensityPinBetaMoment n (a+1) t =
      ∫ u in (0:ℝ)..1, pinBetaBranchIntegrand n a true t u := by
  have hC (m : ℕ) := continuous_pinBetaBranchIntegrand n m false t
  rw [growingDensityPinBetaMoment_eq_false_integral n a, growingDensityPinBetaMoment_eq_false_integral n (a+1),
    ← intervalIntegral.integral_sub ((hC a).intervalIntegrable _ _) ((hC (a+1)).intervalIntegrable _ _)]
  congr 1
  funext u
  simp [pinBetaBranchIntegrand,pow_succ]
  ring

private theorem integral_pinBetaBranchIntegrand_pos (n a : ℕ) (b : Bool) (t : ℝ) :
    0 < ∫ u in (0:ℝ)..1, pinBetaBranchIntegrand n a b t u := by
  apply intervalIntegral.integral_pos zero_lt_one (continuous_pinBetaBranchIntegrand n a b t).continuousOn
    (fun u hu ↦ pinBetaBranchIntegrand_nonneg n a b t ⟨hu.1.le,hu.2⟩)
  refine ⟨1/2,⟨by norm_num,by norm_num⟩,?_⟩
  unfold pinBetaBranchIntegrand growingDensityPinBeta
  split <;> positivity

private theorem integral_pinBetaBranchIntegrand_succ_le (n a : ℕ) (b : Bool) (t : ℝ) :
    (∫ u in (0:ℝ)..1, pinBetaBranchIntegrand n (a+1) b t u) ≤
      ∫ u in (0:ℝ)..1, pinBetaBranchIntegrand n a b t u := by
  apply intervalIntegral.integral_mono_on zero_le_one
    ((continuous_pinBetaBranchIntegrand n (a+1) b t).intervalIntegrable _ _)
    ((continuous_pinBetaBranchIntegrand n a b t).intervalIntegrable _ _)
  intro u hu
  have h : pinBetaBranchIntegrand n (a+1) b t u = pinBetaBranchIntegrand n a b t u*u := by
    unfold pinBetaBranchIntegrand
    rw [pow_succ]
    ring
  rw [h]
  exact mul_le_of_le_one_right (pinBetaBranchIntegrand_nonneg n a b t hu) hu.2

theorem growingDensityPinBetaMoment_pos (n a : ℕ) (t : ℝ) : 0 < growingDensityPinBetaMoment n a t := by
  rw [growingDensityPinBetaMoment_eq_false_integral]
  exact integral_pinBetaBranchIntegrand_pos n a false t

theorem growingDensityPinBetaMoment_sub_succ_pos (n a : ℕ) (t : ℝ) :
    0 < growingDensityPinBetaMoment n a t-growingDensityPinBetaMoment n (a+1) t := by
  rw [growingDensityPinBetaMoment_sub_succ_eq_integral]
  exact integral_pinBetaBranchIntegrand_pos n a true t

theorem growingDensityPinBetaMoment_succ_le (n a : ℕ) (t : ℝ) :
    growingDensityPinBetaMoment n (a+1) t ≤ growingDensityPinBetaMoment n a t := by
  rw [growingDensityPinBetaMoment_eq_false_integral n (a+1),growingDensityPinBetaMoment_eq_false_integral n a]
  exact integral_pinBetaBranchIntegrand_succ_le n a false t

theorem growingDensityPinBetaMoment_sub_succ_le (n a : ℕ) (t : ℝ) :
    growingDensityPinBetaMoment n (a+1) t-growingDensityPinBetaMoment n (a+2) t ≤
      growingDensityPinBetaMoment n a t-growingDensityPinBetaMoment n (a+1) t := by
  rw [growingDensityPinBetaMoment_sub_succ_eq_integral n (a+1),growingDensityPinBetaMoment_sub_succ_eq_integral n a]
  exact integral_pinBetaBranchIntegrand_succ_le n a true t

theorem hasDerivAt_growingDensityPinBetaMoment_sub_succ (n a : ℕ) (t : ℝ) :
    HasDerivAt (fun x ↦ growingDensityPinBetaMoment n a x-growingDensityPinBetaMoment n (a+1) x)
      (((n:ℝ)+2)*(growingDensityPinBetaMoment n (a+1) t-growingDensityPinBetaMoment n (a+2) t)) t := by
  rw [mul_sub]
  change HasDerivAt (growingDensityPinBetaMoment n a-growingDensityPinBetaMoment n (a+1)) _ t
  exact (hasDerivAt_growingDensityPinBetaMoment n a t).sub
    (hasDerivAt_growingDensityPinBetaMoment n (a+1) t)

end NHBandPoisson
