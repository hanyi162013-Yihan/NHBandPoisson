module

public import PeriodicBands.LogSquareQuantileBudget
public import PeriodicBands.NegativeLogCutoff

/-! # Power quantiles imply a uniform empirical squared-log budget -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem square_three_term_le (x y z : ℝ) :
    (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

theorem log_square_le_square {H : ℝ} (hH : 1 ≤ H) : Real.log H ^ 2 ≤ H ^ 2 := by
  have h0 := Real.log_nonneg hH
  have h1 := Real.log_le_sub_one_of_pos (show 0 < H by linarith)
  nlinarith

theorem power_quantile_log_square_sum_bound
    {M q : ℕ} (hq : q ≤ M) (hqPos : 0 < q) (f : ℕ → ℝ)
    {L U d H : ℝ} (hL : 0 ≤ L) (hU : 0 ≤ U) (hd : 0 ≤ d) (hH : 1 ≤ H)
    (hf : ∀ j < M, 0 ≤ f j)
    (hLow : ∀ j < M, j < q → f j ≤ L)
    (hHigh : ∀ j < M, q ≤ j → f j ≤ U + d * Real.log H + d * Real.log ((M : ℝ) / j)) :
    (∑ j ∈ Finset.range M, f j ^ 2) ≤
      q * L ^ 2 + 3 * M * U ^ 2 + 3 * M * d ^ 2 * H ^ 2 + 96 * d ^ 2 * M := by
  let g := fun j : ℕ => (if j < q then L ^ 2 else 0) +
    3 * U ^ 2 + 3 * d ^ 2 * H ^ 2 + 3 * d ^ 2 * Real.log ((M : ℝ) / j) ^ 2
  have hPoint : ∀ j ∈ Finset.range M, f j ^ 2 ≤ g j := by
    intro j hj
    have hjM := Finset.mem_range.mp hj
    by_cases hjq : j < q
    · have hSq := pow_le_pow_left₀ (hf j hjM) (hLow j hjM hjq) 2
      dsimp only [g]
      rw [if_pos hjq]
      nlinarith [sq_nonneg U, sq_nonneg d, sq_nonneg H,
        mul_nonneg (sq_nonneg d) (sq_nonneg H),
        mul_nonneg (sq_nonneg d) (sq_nonneg (Real.log ((M : ℝ) / j)))]
    · have hjPos : 0 < j := by omega
      have hRatio : 1 ≤ (M : ℝ) / j := by
        apply (one_le_div (by exact_mod_cast hjPos : (0 : ℝ) < j)).mpr
        exact_mod_cast hjM.le
      have hLogH : 0 ≤ Real.log H := Real.log_nonneg hH
      have hLogRatio : 0 ≤ Real.log ((M : ℝ) / j) := Real.log_nonneg hRatio
      have hSq := pow_le_pow_left₀ (hf j hjM) (hHigh j hjM (by omega)) 2
      have hThree := square_three_term_le U (d * Real.log H) (d * Real.log ((M : ℝ) / j))
      have hHsq := mul_le_mul_of_nonneg_left (log_square_le_square hH) (sq_nonneg d)
      dsimp only [g]
      rw [if_neg hjq]
      nlinarith
  have hLowSum : (∑ j ∈ Finset.range M, if j < q then L ^ 2 else (0 : ℝ)) = q * L ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ hq]
    have hFirst : (∑ j ∈ Finset.range q, if j < q then L ^ 2 else (0 : ℝ)) = q * L ^ 2 := by
      simp only [Finset.mem_range, Finset.sum_ite_of_true (fun j hj => Finset.mem_range.mp hj), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hLast : (∑ j ∈ Finset.Ico q M, if j < q then L ^ 2 else (0 : ℝ)) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg (not_lt.mpr (Finset.mem_Ico.mp hj).1)]
    rw [hFirst, hLast, add_zero]
  have hSum := Finset.sum_le_sum hPoint
  dsimp only [g] at hSum
  simp only [Finset.sum_add_distrib, hLowSum, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum] at hSum
  have hRatioSum := sum_log_square_quotient_le M
  have hScaled := mul_le_mul_of_nonneg_left hRatioSum (show 0 ≤ 3 * d ^ 2 by positivity)
  nlinarith

end PeriodicBands
