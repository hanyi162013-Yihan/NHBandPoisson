module

public import NHBandPoisson.PoissonCountMean
public import NHBandPoisson.PlanarPoissonWindows

/-! The first factorial generating function of a Poisson count. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

def countFactorialPower (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (n + 1 : ℕ) * u^n

theorem countFactorialPower_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    countFactorialPower u n ∈ Icc (0 : ℝ) (n : ℝ) := by
  cases n with
  | zero => simp [countFactorialPower]
  | succ n =>
      change 0 ≤ (↑(n + 1) : ℝ) * u^n ∧ (↑(n + 1) : ℝ) * u^n ≤ ↑(n + 1)
      exact ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 n),
        mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hu.1 hu.2)⟩

theorem integral_countFactorialPower_poissonMeasure (a : ℝ≥0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ n, countFactorialPower u n ∂poissonMeasure a) =
      (a : ℝ) * Real.exp ((a : ℝ) * (u - 1)) := by
  let f (n : ℕ) := Real.exp (-(a : ℝ)) * (a : ℝ)^n / (n.factorial : ℝ) * countFactorialPower u n
  have hSucc : HasSum (fun n ↦ f (n + 1)) ((a : ℝ) * Real.exp ((a : ℝ) * (u - 1))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp ((a : ℝ)*u)).mul_left ((a : ℝ) * Real.exp (-(a : ℝ)))
    rw [← Real.exp_eq_exp_ℝ, mul_assoc, ← Real.exp_add,
      show -(a : ℝ) + (a : ℝ) * u = (a : ℝ) * (u - 1) by ring] at h
    convert h using 1
    funext n
    unfold f countFactorialPower
    rw [Nat.factorial_succ, Nat.cast_mul, mul_pow, pow_succ' (a : ℝ) n]
    field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity, show (n.factorial : ℝ) ≠ 0 by positivity]
  have hS := (hasSum_nat_add_iff (f := f) 1).mp hSucc
  have hF : HasSum f ((a : ℝ) * Real.exp ((a : ℝ) * (u - 1))) := by
    simpa only [f, Finset.sum_range_one, countFactorialPower, mul_zero, add_zero] using hS
  have hInt : Integrable (countFactorialPower u) (poissonMeasure a) :=
    (integrable_poissonCount a).mono Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun n ↦ by
        rw [Real.norm_of_nonneg (countFactorialPower_mem_Icc hu n).1, Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact (countFactorialPower_mem_Icc hu n).2)
  exact ((hasSum_integral_poissonMeasure hInt).unique (by simpa only [f, smul_eq_mul] using hF))

end NHBandPoisson
