module

public import NHBandPoisson.PoissonCountFactorialGenerating

/-! All descending factorial generating functions of a Poisson count. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace NHBandPoisson

def countDescendingFactorialPower (k : ℕ) (u : ℝ) (n : ℕ) : ℝ :=
  (n.descFactorial k : ℝ) * u^(n - k)

theorem countDescendingFactorialPower_mem_Icc (k : ℕ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (n : ℕ) :
    countDescendingFactorialPower k u n ∈ Icc (0 : ℝ) (n.descFactorial k : ℝ) :=
  ⟨mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu.1 _),
    mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ hu.1 hu.2)⟩

theorem integral_countDescendingFactorialPower_poissonMeasure (a : ℝ≥0) (k : ℕ) {u : ℝ}
    (hu : 0 ≤ u) :
    Integrable (countDescendingFactorialPower k u) (poissonMeasure a) ∧
      (∫ n, countDescendingFactorialPower k u n ∂poissonMeasure a) =
        (a : ℝ)^k * Real.exp ((a : ℝ) * (u - 1)) := by
  let f (n : ℕ) := Real.exp (-(a : ℝ)) * (a : ℝ)^n / (n.factorial : ℝ) *
    countDescendingFactorialPower k u n
  have hTail : HasSum (fun n ↦ f (n + k)) ((a : ℝ)^k * Real.exp ((a : ℝ) * (u - 1))) := by
    have h := (NormedSpace.expSeries_div_hasSum_exp ((a : ℝ) * u)).mul_left ((a : ℝ)^k * Real.exp (-(a : ℝ)))
    rw [← Real.exp_eq_exp_ℝ, mul_assoc, ← Real.exp_add,
      show -(a : ℝ) + (a : ℝ) * u = (a : ℝ) * (u - 1) by ring] at h
    convert h using 1
    funext n
    have hFactor : (n.factorial : ℝ) * ((n + k).descFactorial k : ℝ) = ((n + k).factorial : ℝ) := by
      have hF := Nat.factorial_mul_descFactorial (n := n + k) (k := k) (by omega)
      rw [Nat.add_sub_cancel] at hF
      exact_mod_cast hF
    simp only [f, countDescendingFactorialPower, Nat.add_sub_cancel, ← hFactor, pow_add, mul_pow]
    have hn : (n.factorial : ℝ) ≠ 0 := by positivity
    have hk : ((n + k).descFactorial k : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (show k ≤ n + k by omega)).ne'
    field_simp [hn, hk]
  have hHead : ∑ n ∈ Finset.range k, f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    simp [f, countDescendingFactorialPower, Nat.descFactorial_of_lt (Finset.mem_range.mp hn)]
  have h : HasSum f ((a : ℝ)^k * Real.exp ((a : ℝ) * (u - 1))) := by
    simpa only [hHead, add_zero] using (hasSum_nat_add_iff (f := f) k).mp hTail
  have hInt : Integrable (countDescendingFactorialPower k u) (poissonMeasure a) := by
    rw [integrable_poissonMeasure_iff]
    have hNorm n : ‖countDescendingFactorialPower k u n‖ = countDescendingFactorialPower k u n :=
      Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hu _))
    simpa only [hNorm, f] using h.summable
  exact ⟨hInt, (hasSum_integral_poissonMeasure hInt).unique (by simpa only [f, smul_eq_mul] using h)⟩

theorem integrable_poissonCount_descFactorial (a : ℝ≥0) (k : ℕ) :
    Integrable (fun n : ℕ ↦ (n.descFactorial k : ℝ)) (poissonMeasure a) := by
  have h (n : ℕ) : countDescendingFactorialPower k 1 n = n.descFactorial k := by
    simp [countDescendingFactorialPower]
  exact (integral_countDescendingFactorialPower_poissonMeasure a k zero_le_one).1.congr (ae_of_all _ h)

end NHBandPoisson
