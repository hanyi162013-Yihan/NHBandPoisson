module

public import EllipticLaw.Appendix.LogSquareBounds
public import PeriodicBands.ChronologicalLogCost
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A dimension-free squared logarithmic quantile budget

The elementary telescoping square-root bound replaces a log-sum integral:
sum_{j=1}^M log(M/j)^2 <= 32 M. This will let C.11 use the second
moment of H0 directly, without a separate H0 cutoff.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem inverse_sqrt_successor_le_increment (n : ℕ) :
    1 / Real.sqrt ((n : ℝ) + 1) ≤ 2 * (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n) := by
  have hb : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  apply (div_le_iff₀ hb).mpr
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
    Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity),
    sq_nonneg (Real.sqrt ((n : ℝ) + 1) - Real.sqrt n)]

theorem sum_inverse_sqrt_successor_le (M : ℕ) :
    (∑ j ∈ Finset.range M, 1 / Real.sqrt ((j : ℝ) + 1)) ≤ 2 * Real.sqrt M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith [inverse_sqrt_successor_le_increment M]

theorem log_square_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 ≤ x := by linarith
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have h := EllipticLaw.log_one_add_square_le_four_mul (show 0 ≤ Real.sqrt x - 1 by linarith)
  rw [show 1 + (Real.sqrt x - 1) = Real.sqrt x by ring, Real.log_sqrt hx0] at h
  nlinarith

theorem sum_sqrt_quotient_successor_le (M : ℕ) :
    (∑ j ∈ Finset.range M, Real.sqrt ((M : ℝ) / ((j : ℝ) + 1))) ≤ 2 * M := by
  have hEq : (∑ j ∈ Finset.range M, Real.sqrt ((M : ℝ) / ((j : ℝ) + 1))) =
      Real.sqrt M * ∑ j ∈ Finset.range M, 1 / Real.sqrt ((j : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Real.sqrt_div (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
    ring
  rw [hEq]
  have h := mul_le_mul_of_nonneg_left (sum_inverse_sqrt_successor_le M) (Real.sqrt_nonneg (M : ℝ))
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]

theorem sum_log_square_quotient_successor_le (M : ℕ) :
    (∑ j ∈ Finset.range M, Real.log ((M : ℝ) / ((j : ℝ) + 1)) ^ 2) ≤ 32 * M := by
  calc
    _ ≤ ∑ j ∈ Finset.range M, 16 * Real.sqrt ((M : ℝ) / ((j : ℝ) + 1)) := by
      apply Finset.sum_le_sum
      intro j hj
      apply log_square_le_sixteen_sqrt
      apply (one_le_div (by positivity : 0 < (j : ℝ) + 1)).mpr
      have hjM : j + 1 ≤ M := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      exact_mod_cast hjM
    _ = 16 * ∑ j ∈ Finset.range M, Real.sqrt ((M : ℝ) / ((j : ℝ) + 1)) := (Finset.mul_sum ..).symm
    _ ≤ 32 * M := by linarith [sum_sqrt_quotient_successor_le M]

theorem sum_log_square_quotient_le (M : ℕ) :
    (∑ j ∈ Finset.range M, Real.log ((M : ℝ) / (j : ℝ)) ^ 2) ≤ 32 * M := by
  calc
    _ ≤ ∑ j ∈ Finset.range (M + 1), Real.log ((M : ℝ) / (j : ℝ)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun j _ _ => sq_nonneg _)
    _ = ∑ j ∈ Finset.range M, Real.log ((M : ℝ) / ((j : ℝ) + 1)) ^ 2 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, div_zero, Real.log_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, Nat.cast_add, Nat.cast_one]
    _ ≤ 32 * M := sum_log_square_quotient_successor_le M

end PeriodicBands
