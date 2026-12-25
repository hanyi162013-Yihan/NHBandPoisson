module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorial.BigOperators
public import Mathlib.Algebra.BigOperators.Fin

/-! # The linear logarithmic cost of chronological square-root scales

The single w-th term of the positive exponential series gives
`w^w / w! <= exp(w)`. No Stirling estimate is needed.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem log_factorial_lower_from_exponential_series (w : ℕ) :
    (w : ℝ) * Real.log w - w ≤ Real.log (w.factorial : ℝ) := by
  by_cases hw : w = 0
  · simp [hw]
  · have hwPos : 0 < (w : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
    have hFact : 0 < (w.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos w
    have hSeries := Real.pow_div_factorial_le_exp (w : ℝ) (Nat.cast_nonneg w : (0 : ℝ) ≤ w) w
    have hLog := Real.log_le_log (div_pos (pow_pos hwPos w) hFact) hSeries
    rw [Real.log_div (pow_pos hwPos w).ne' hFact.ne', Real.log_pow, Real.log_exp] at hLog
    linarith

theorem sum_fin_log_succ_eq_log_factorial (w : ℕ) :
    (∑ i : Fin w, Real.log ((i.val : ℝ) + 1)) = Real.log (w.factorial : ℝ) := by
  have hProd : (∏ i : Fin w, ((i.val + 1 : ℕ) : ℝ)) = (w.factorial : ℝ) := by
    have hNat : (∏ i : Fin w, (i.val + 1 : ℕ)) = w.factorial := by
      exact (Fin.prod_univ_eq_prod_range (fun j : ℕ => j + 1) w).trans
        (Nat.factorial_eq_prod_range_add_one w).symm
    exact_mod_cast hNat
  simp only [Nat.cast_add, Nat.cast_one] at hProd
  rw [← Real.log_prod (fun i _ => by positivity), hProd]

theorem chronological_logarithmic_cost_bound (w : ℕ) :
    (∑ i : Fin w, Real.log ((w : ℝ) / ((i.val : ℝ) + 1))) ≤ w := by
  by_cases hw : w = 0
  · simp [hw]
  · have hwPos : 0 < (w : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hw
    have hEq : (∑ i : Fin w, Real.log ((w : ℝ) / ((i.val : ℝ) + 1))) =
        (w : ℝ) * Real.log w - Real.log (w.factorial : ℝ) := by
      have hDiv (i : Fin w) : Real.log ((w : ℝ) / ((i.val : ℝ) + 1)) =
          Real.log w - Real.log ((i.val : ℝ) + 1) := Real.log_div hwPos.ne' (by positivity)
      simp_rw [hDiv]
      rw [Finset.sum_sub_distrib, sum_fin_log_succ_eq_log_factorial]
      simp
    rw [hEq]
    linarith [log_factorial_lower_from_exponential_series w]

end PeriodicBands
