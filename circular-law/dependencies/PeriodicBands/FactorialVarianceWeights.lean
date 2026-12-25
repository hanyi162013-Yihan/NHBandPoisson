module

public import PeriodicBands.ChronologicalLogCost
public import PeriodicBands.MinorPermanentWeights

/-! # Uniform exponential bounds for all dense noise permanents

The lower factorial ratio follows from a single positive term of exp(w),
and the upper ratio from a! <= a^a <= w^a. No asymptotic factorial estimate
or separate entropy minimization is needed.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem factorial_variance_ratio_lower {w : ℕ} (hw : 0 < w) (a : ℕ) :
    Real.exp (-(w : ℝ)) ≤ (a.factorial : ℝ) / (w : ℝ) ^ a := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hF : (0 : ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have h := (div_le_iff₀ hF).mp (Real.pow_div_factorial_le_exp (w : ℝ) hwR.le a)
  rw [Real.exp_neg]
  apply (le_div_iff₀ (pow_pos hwR a)).mpr
  exact (inv_mul_le_iff₀ (Real.exp_pos _)).mpr (by simpa [mul_comm] using h)

theorem factorial_variance_ratio_upper {w a : ℕ} (hw : 0 < w) (ha : a ≤ w) :
    (a.factorial : ℝ) / (w : ℝ) ^ a ≤ 1 := by
  have h : a.factorial ≤ w ^ a := (Nat.factorial_le_pow a).trans (Nat.pow_le_pow_left ha a)
  apply (div_le_one (pow_pos (by exact_mod_cast hw : (0 : ℝ) < w) a)).mpr
  exact_mod_cast h

theorem positive_power_uniform_log_bounds {t : ℝ} (ht : 0 < t) {a w : ℕ} (ha : a ≤ w) :
    Real.exp (-|Real.log t| * w) ≤ t ^ a ∧ t ^ a ≤ Real.exp (|Real.log t| * w) := by
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have haw : (a : ℝ) ≤ w := by exact_mod_cast ha
  have hLower := mul_le_mul_of_nonneg_left haw (abs_nonneg (Real.log t))
  have hUpper := mul_le_mul_of_nonneg_left (le_abs_self (Real.log t)) ha0
  have hAbs := mul_le_mul_of_nonneg_left (neg_abs_le (Real.log t)) ha0
  have hExp : t ^ a = Real.exp ((a : ℝ) * Real.log t) := by rw [Real.exp_nat_mul, Real.exp_log ht]
  rw [hExp]
  constructor <;> apply Real.exp_le_exp.mpr <;> nlinarith

theorem factorial_weight_uniform_bounds {ell L : ℝ} (hell : 0 < ell) (hL : 0 < L)
    {w a : ℕ} (hw : 0 < w) (ha : a ≤ w) :
    Real.exp (-(1 + |Real.log (ell ^ 2)|) * w) ≤ (a.factorial : ℝ) * (ell ^ 2 / w) ^ a ∧
      (a.factorial : ℝ) * (L ^ 2 / w) ^ a ≤ Real.exp (|Real.log (L ^ 2)| * w) := by
  have hEll := positive_power_uniform_log_bounds (sq_pos_of_pos hell) ha
  have hTop := positive_power_uniform_log_bounds (sq_pos_of_pos hL) ha
  constructor
  · have h := mul_le_mul (factorial_variance_ratio_lower hw a) hEll.1
      (Real.exp_pos _).le (by positivity : 0 ≤ (a.factorial : ℝ) / (w : ℝ) ^ a)
    convert h using 1
    · rw [← Real.exp_add]
      congr 1
      ring
    · rw [div_pow]
      ring
  · have h := mul_le_mul (factorial_variance_ratio_upper hw ha) hTop.2
      (pow_nonneg (sq_nonneg L) a) (by norm_num : (0 : ℝ) ≤ 1)
    simpa only [one_mul, div_pow, mul_div_assoc, div_mul_eq_mul_div] using h

end PeriodicBands
