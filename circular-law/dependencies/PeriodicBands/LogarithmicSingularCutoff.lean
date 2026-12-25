module

public import PeriodicBands.LogSquareQuantileBudget
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # A logarithmic quantile cutoff with square-root exceptional probability -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def logarithmicSingularCutoff (c : ℝ) (w : ℕ) : ℕ :=
  2 + ⌈(4 / c) * (1 + Real.log w)⌉₊

theorem logarithmic_singular_cutoff_ge_two (c : ℝ) (w : ℕ) :
    2 ≤ logarithmicSingularCutoff c w := by unfold logarithmicSingularCutoff; omega

theorem logarithmic_singular_cutoff_upper {c : ℝ} (hc : 0 < c) {w : ℕ} (hw : 0 < w) :
    (logarithmicSingularCutoff c w : ℝ) ≤ (3 + 4 / c) * (1 + Real.log w) := by
  have hLog : 0 ≤ Real.log (w : ℝ) := Real.log_natCast_nonneg w
  have hCeil := Nat.ceil_lt_add_one (show 0 ≤ (4 / c) * (1 + Real.log (w : ℝ)) by positivity)
  unfold logarithmicSingularCutoff
  push_cast
  nlinarith

theorem logarithmic_singular_quantile_failure {c : ℝ} (hc : 0 < c) {w : ℕ} (hw : 0 < w) :
    3 * (w : ℝ) ^ 2 * Real.exp (-c * logarithmicSingularCutoff c w) ≤
      3 / Real.sqrt w := by
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hRoot : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwR
  have hCeil := Nat.le_ceil ((4 / c) * (1 + Real.log (w : ℝ)))
  have hProduct := mul_le_mul_of_nonneg_left hCeil hc.le
  have hCancel : c * ((4 / c) * (1 + Real.log (w : ℝ))) = 4 * (1 + Real.log w) := by
    field_simp
  have hExponent : -c * (logarithmicSingularCutoff c w : ℝ) ≤ -((4 : ℝ) * Real.log w) := by
    rw [hCancel] at hProduct
    unfold logarithmicSingularCutoff
    push_cast
    nlinarith
  have hExp : Real.exp (-c * logarithmicSingularCutoff c w) ≤ 1 / (w : ℝ) ^ 4 := by
    apply (Real.exp_le_exp.mpr hExponent).trans_eq
    rw [Real.exp_neg]
    have hPow := Real.exp_nat_mul (Real.log (w : ℝ)) 4
    norm_num only [Nat.cast_ofNat] at hPow
    rw [hPow, Real.exp_log hwR]
    simp only [one_div]
  calc
    _ ≤ 3 * (w : ℝ) ^ 2 * (1 / (w : ℝ) ^ 4) :=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _ = 3 / (w : ℝ) ^ 2 := by field_simp
    _ ≤ 3 / Real.sqrt w := div_le_div_of_nonneg_left (by norm_num) hRoot
      ((Real.sqrt_le_self_iff.mpr (Or.inr hwOne)).trans
        (by nlinarith [sq_nonneg ((w : ℝ) - 1)]))

theorem one_add_log_nat_square_linear {w : ℕ} (hw : 0 < w) :
    (1 + Real.log (w : ℝ)) ^ 2 ≤ 34 * w := by
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hRoot : Real.sqrt (w : ℝ) ≤ w := Real.sqrt_le_self_iff.mpr (Or.inr hwOne)
  have hSquare := log_square_le_sixteen_sqrt hwOne
  nlinarith [sq_nonneg (1 - Real.log (w : ℝ))]

end PeriodicBands
