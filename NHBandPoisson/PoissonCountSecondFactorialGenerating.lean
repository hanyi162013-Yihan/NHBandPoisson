module

public import NHBandPoisson.PoissonCountFactorialGenerating
public import NHBandPoisson.PoissonCountVariance

/-! The second factorial generating function counts ordered pairs of
distinct Poisson sample labels. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

def countSecondFactorialPower (u : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | n + 2 => ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * u^n

theorem countSecondFactorialPower_mem_Icc {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    countSecondFactorialPower u n ∈ Icc (0 : ℝ) ((n : ℝ)^2) := by
  match n with
  | 0 => simp [countSecondFactorialPower]
  | 1 => simp [countSecondFactorialPower]
  | n + 2 =>
      change 0 ≤ (↑(n + 2) : ℝ) * (↑(n + 1) : ℝ) * u^n ∧ _ ≤ (↑(n + 2) : ℝ)^2
      have h₀ : 0 ≤ (↑(n + 2) : ℝ) * (↑(n + 1) : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      refine ⟨mul_nonneg h₀ (pow_nonneg hu.1 _), (mul_le_of_le_one_right h₀ (pow_le_one₀ hu.1 hu.2)).trans ?_⟩
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show n + 1 ≤ n + 2 by omega)) (Nat.cast_nonneg _)

theorem integral_countSecondFactorialPower_poissonMeasure (a : ℝ≥0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ n, countSecondFactorialPower u n ∂poissonMeasure a) =
      (a : ℝ)^2 * Real.exp ((a : ℝ) * (u - 1)) := by
  let f (n : ℕ) := Real.exp (-(a : ℝ)) * (a : ℝ)^n / (n.factorial : ℝ) * countSecondFactorialPower u n
  have hSucc : HasSum (fun n ↦ f (n + 2)) ((a : ℝ)^2 * Real.exp ((a : ℝ) * (u - 1))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp ((a : ℝ)*u)).mul_left ((a : ℝ)^2 * Real.exp (-(a : ℝ)))
    rw [← Real.exp_eq_exp_ℝ, mul_assoc, ← Real.exp_add,
      show -(a : ℝ) + (a : ℝ) * u = (a : ℝ) * (u - 1) by ring] at h
    convert h using 1
    funext n
    unfold f countSecondFactorialPower
    rw [show n + 2 = (n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ n,
      Nat.cast_mul, Nat.cast_mul, mul_pow, pow_succ' (a : ℝ) (n+1), pow_succ' (a : ℝ) n]
    push_cast
    field_simp [show (n : ℝ) + 1 ≠ 0 by positivity, show (n : ℝ) + 1 + 1 ≠ 0 by positivity,
      show (n.factorial : ℝ) ≠ 0 by positivity]
    <;> ring
  have hS := (hasSum_nat_add_iff (f := f) 2).mp hSucc
  have hF : HasSum f ((a : ℝ)^2 * Real.exp ((a : ℝ) * (u - 1))) := by
    simpa [f, Finset.sum_range_succ, countSecondFactorialPower] using hS
  have hInt : Integrable (countSecondFactorialPower u) (poissonMeasure a) :=
    (integrable_poissonCount_square a).mono Measurable.of_discrete.aestronglyMeasurable
      (Eventually.of_forall fun n ↦ by
        rw [Real.norm_of_nonneg (countSecondFactorialPower_mem_Icc hu n).1, Real.norm_of_nonneg (sq_nonneg _)]
        exact (countSecondFactorialPower_mem_Icc hu n).2)
  exact ((hasSum_integral_poissonMeasure hInt).unique (by simpa only [f, smul_eq_mul] using hF))

end NHBandPoisson
