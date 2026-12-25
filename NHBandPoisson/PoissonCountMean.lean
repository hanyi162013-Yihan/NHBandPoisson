module

public import Mathlib.Probability.Distributions.Poisson.Basic

/-! The Poisson count has finite first moment equal to its rate. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

theorem hasSum_poissonCountMean (a : ℝ≥0) :
    HasSum (fun n : ℕ ↦ Real.exp (-(a:ℝ))*(a:ℝ)^n/(n.factorial:ℝ)*(n:ℝ)) (a:ℝ) := by
  let f (n : ℕ) := Real.exp (-(a:ℝ))*(a:ℝ)^n/(n.factorial:ℝ)*(n:ℝ)
  have hSucc : HasSum (fun n : ℕ ↦ f (n+1)) (a:ℝ) := by
    have h := (hasSum_one_poissonMeasure a).mul_left (a:ℝ)
    rw [mul_one] at h
    convert h using 1
    funext n
    unfold f
    rw [Nat.factorial_succ,Nat.cast_mul,pow_succ]
    field_simp [show ((n+1:ℕ):ℝ)≠0 by positivity,show (n.factorial:ℝ)≠0 by positivity]
  have h := (hasSum_nat_add_iff (f:=f) 1).mp hSucc
  simpa only [f,Finset.sum_range_one,Nat.cast_zero,mul_zero,add_zero] using h

theorem integrable_poissonCount (a : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n:ℝ)) (poissonMeasure a) := by
  rw [integrable_poissonMeasure_iff]
  simp only [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact (hasSum_poissonCountMean a).summable

theorem integral_poissonCount (a : ℝ≥0) :
    (∫ n : ℕ,(n:ℝ) ∂poissonMeasure a)=a := by
  have h := hasSum_integral_poissonMeasure (integrable_poissonCount a)
  have he : HasSum (fun n : ℕ ↦ Real.exp (-(a:ℝ))*(a:ℝ)^n/(n.factorial:ℝ)*(n:ℝ))
      (∫ n : ℕ,(n:ℝ) ∂poissonMeasure a) := by simpa only [smul_eq_mul] using h
  exact he.unique (hasSum_poissonCountMean a)

end NHBandPoisson
