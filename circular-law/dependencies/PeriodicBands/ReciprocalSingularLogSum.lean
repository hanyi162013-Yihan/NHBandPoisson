module

public import Mathlib.Analysis.SpecialFunctions.Log.Sum

/-! # A linear budget for the reciprocal singular-value logarithms -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem half_log_one_add_square_le_log_one_add {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t ^ 2) / 2 ≤ Real.log (1 + t) := by
  have h := Real.log_le_log (by positivity : 0 < 1 + t ^ 2)
    (by nlinarith : 1 + t ^ 2 ≤ (1 + t) ^ 2)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem reciprocal_singular_log_sum {K : ℝ} (hK : 0 ≤ K) {w : ℕ} (hw : 0 < w) :
    (∑ j : Fin w, Real.log (1 + K * w / (j.val + 1 : ℕ))) ≤
      (w : ℝ) * (1 + Real.log (1 + K)) := by
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hEach (j : Fin w) : Real.log (1 + K * w / (j.val + 1 : ℕ)) ≤
      Real.log (1 + K) + Real.log w - Real.log (j.val + 1 : ℕ) := by
    have hj : (0 : ℝ) < (j.val + 1 : ℕ) := by positivity
    have hjw : ((j.val + 1 : ℕ) : ℝ) ≤ w := by exact_mod_cast j.isLt
    have hArg : 1 + K * w / (j.val + 1 : ℕ) ≤
        (1 + K) * w / (j.val + 1 : ℕ) := by
      apply (le_div_iff₀ hj).mpr
      rw [add_mul, div_mul_cancel₀ _ hj.ne']
      nlinarith
    have hLog := Real.log_le_log (by positivity : 0 < 1 + K * w / (j.val + 1 : ℕ)) hArg
    rw [Real.log_div (mul_pos (by positivity) hwR).ne' hj.ne',
      Real.log_mul (by positivity : 1 + K ≠ 0) hwR.ne'] at hLog
    exact hLog
  have hLower : (w : ℝ) * Real.log w - w ≤
      ∑ j : Fin w, Real.log (j.val + 1 : ℕ) := by
    have h := Real.le_sum_log_nat w
    rw [Real.sum_log_eq_log_factorial] at h
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.log (j + 1 : ℕ)) w]
    simpa only [Nat.cast_add, Nat.cast_one, Real.sum_log_add_one_eq_log_factorial] using h
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hEach j)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hSum
  nlinarith

end PeriodicBands
