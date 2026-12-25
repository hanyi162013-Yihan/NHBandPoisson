module

public import NHBandPoisson.PoissonCountMean
public import Mathlib.Probability.Moments.Variance

/-! The second factorial moment of a Poisson count is the squared rate. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace NHBandPoisson

theorem hasSum_poissonCountFactorialSecond (a : ℝ≥0) :
    HasSum (fun n : ℕ ↦ Real.exp (-(a : ℝ)) * (a : ℝ)^n / (n.factorial : ℝ) *
      ((n : ℝ) * ((n : ℝ) - 1))) ((a : ℝ)^2) := by
  let f (n : ℕ) := Real.exp (-(a : ℝ)) * (a : ℝ)^n / (n.factorial : ℝ) *
    ((n : ℝ) * ((n : ℝ) - 1))
  have hSucc : HasSum (fun n : ℕ ↦ f (n + 2)) ((a : ℝ)^2) := by
    have h := (hasSum_one_poissonMeasure a).mul_left ((a : ℝ)^2)
    rw [mul_one] at h
    convert h using 1
    funext n
    unfold f
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ n,
      Nat.cast_mul, Nat.cast_mul, pow_succ, pow_succ _ n]
    push_cast
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 1 + 1 ≠ 0 by positivity,
      show (n.factorial : ℝ) ≠ 0 by positivity]
    <;> ring
  have h := (hasSum_nat_add_iff (f := f) 2).mp hSucc
  simpa [f, Finset.sum_range_succ] using h

theorem hasSum_poissonCountSecond (a : ℝ≥0) :
    HasSum (fun n : ℕ ↦ Real.exp (-(a : ℝ)) * (a : ℝ)^n / (n.factorial : ℝ) *
      (n : ℝ)^2) ((a : ℝ)^2 + a) := by
  convert (hasSum_poissonCountFactorialSecond a).add (hasSum_poissonCountMean a) using 1
  funext n
  ring

theorem integrable_poissonCount_square (a : ℝ≥0) :
    Integrable (fun n : ℕ ↦ (n : ℝ)^2) (poissonMeasure a) := by
  rw [integrable_poissonMeasure_iff]
  simp only [Real.norm_of_nonneg (sq_nonneg _)]
  exact (hasSum_poissonCountSecond a).summable

theorem memLp_poissonCount (a : ℝ≥0) :
    MemLp (fun n : ℕ ↦ (n : ℝ)) 2 (poissonMeasure a) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr (integrable_poissonCount_square a)

theorem variance_poissonCount (a : ℝ≥0) :
    Var[(fun n : ℕ ↦ (n : ℝ)); poissonMeasure a] = a := by
  rw [variance_eq_sub (memLp_poissonCount a), integral_poissonCount]
  have h := hasSum_integral_poissonMeasure (integrable_poissonCount_square a)
  have he : (∫ n : ℕ, (n : ℝ)^2 ∂poissonMeasure a) = (a : ℝ)^2 + a := by
    simp only [smul_eq_mul] at h
    exact h.unique (hasSum_poissonCountSecond a)
  change (∫ n : ℕ, (n : ℝ)^2 ∂poissonMeasure a) - (a : ℝ)^2 = a
  rw [he]
  ring

end NHBandPoisson
