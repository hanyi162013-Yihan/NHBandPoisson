module

public import PeriodicBands.PivotEliminationOperatorBounds

/-! # Elementary powers and logarithms used in the half-pivot exposure -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem sixth_power_pivot_inverse_scale {w r : ℕ} (hw : 2 ≤ w) (hr : r ≤ w) :
    ((r : ℝ) / (w : ℝ) ^ 6) * (w : ℝ) ^ 2 ≤ 1 / 2 ∧
      (r : ℝ) / (w : ℝ) ^ 6 ≤ 1 / 2 := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hwTwo : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hwOne : (1 : ℝ) ≤ w := by linarith
  have hrR : (r : ℝ) ≤ w := by exact_mod_cast hr
  have hCube : (2 : ℝ) ≤ (w : ℝ) ^ 3 := hwTwo.trans
    (by simpa only [pow_one] using pow_le_pow_right₀ hwOne (by omega : 1 ≤ 3))
  have hFirst : ((r : ℝ) / (w : ℝ) ^ 6) * (w : ℝ) ^ 2 ≤ 1 / 2 := by
    calc
      _ = ((r : ℝ) * (w : ℝ) ^ 2) / (w : ℝ) ^ 6 := by ring
      _ ≤ (w : ℝ) ^ 3 / (w : ℝ) ^ 6 := div_le_div_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_right hrR (sq_nonneg (w : ℝ))]) (by positivity)
      _ = 1 / (w : ℝ) ^ 3 := by field_simp
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hCube
  have hSquare : (1 : ℝ) ≤ (w : ℝ) ^ 2 := one_le_pow₀ hwOne
  have hNonneg : 0 ≤ (r : ℝ) / (w : ℝ) ^ 6 := by positivity
  exact ⟨hFirst, by nlinarith [mul_le_mul_of_nonneg_left hSquare hNonneg]⟩

theorem pivot_exposure_polynomial_scale {w : ℕ} (hw : 2 ≤ w) :
    (2 + (w : ℝ)) * (w : ℝ) ^ 2 * (2 + (w : ℝ)) ≤ (w : ℝ) ^ 6 := by
  have hwTwo : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hSquare : (4 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
  calc
    _ ≤ (2 * (w : ℝ)) * (w : ℝ) ^ 2 * (2 * (w : ℝ)) := by gcongr <;> linarith
    _ = 4 * (w : ℝ) ^ 4 := by ring
    _ ≤ (w : ℝ) ^ 6 := by nlinarith [mul_le_mul_of_nonneg_right hSquare (pow_nonneg (by positivity : (0 : ℝ) ≤ w) 4)]

theorem pivot_correction_polynomial_scale {w : ℕ} (hw : 2 ≤ w) :
    (w : ℝ) ^ 6 + ((w : ℝ) ^ 6) ^ 2 ≤ (w : ℝ) ^ 13 := by
  have hwTwo : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hPower : (w : ℝ) ^ 6 ≤ (w : ℝ) ^ 12 := pow_le_pow_right₀ (by linarith) (by omega)
  have hMul := mul_le_mul_of_nonneg_right hwTwo (pow_nonneg (by positivity : (0 : ℝ) ≤ w) 12)
  nlinarith

theorem half_pivot_residual_norm_log_budget {w s : ℕ} (hw : 2 ≤ w)
    {V : ℝ} (hV : 0 ≤ V) (E G : Matrix (Fin s) (Fin s) ℂ)
    (hE : ‖E‖ ≤ (w : ℝ) ^ 7 * Real.exp (2 * V / w)) (hG : ‖G‖ ≤ (w : ℝ) ^ 13) :
    Real.log (1 + ‖E + G‖) ≤ 15 * Real.log w + 2 * V / w := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hwTwo : (2 : ℝ) ≤ w := by exact_mod_cast hw
  have hwOne : (1 : ℝ) ≤ w := by linarith
  have hExp : 1 ≤ Real.exp (2 * V / w) := Real.one_le_exp_iff.mpr (by positivity)
  have hOne : (1 : ℝ) ≤ (w : ℝ) ^ 13 := one_le_pow₀ hwOne
  have hSeven : (w : ℝ) ^ 7 ≤ (w : ℝ) ^ 13 := pow_le_pow_right₀ hwOne (by omega)
  have hSquare : (3 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
  have hPolynomial : 1 + (w : ℝ) ^ 7 + (w : ℝ) ^ 13 ≤ (w : ℝ) ^ 15 := by
    have h := mul_le_mul_of_nonneg_right hSquare (pow_nonneg hwR.le 13)
    nlinarith
  have hUpper : 1 + ‖E + G‖ ≤ (w : ℝ) ^ 15 * Real.exp (2 * V / w) := by
    calc
      _ ≤ 1 + (w : ℝ) ^ 7 * Real.exp (2 * V / w) + (w : ℝ) ^ 13 := by linarith [norm_add_le E G]
      _ ≤ (1 + (w : ℝ) ^ 7 + (w : ℝ) ^ 13) * Real.exp (2 * V / w) := by
        nlinarith [mul_le_mul_of_nonneg_left hExp (show 0 ≤ 1 + (w : ℝ) ^ 13 by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right hPolynomial (Real.exp_pos _).le
  have hLog := Real.log_le_log (by positivity : 0 < 1 + ‖E + G‖) hUpper
  rw [Real.log_mul (pow_pos hwR 15).ne' (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at hLog
  norm_num only [Nat.cast_ofNat] at hLog
  exact hLog

theorem half_width_residual_norm_budget {w s : ℕ} (hw : 0 < w) (hs : 0 < s)
    (hsw : s ≤ w) (hHalf : w ≤ 2 * s) {V t : ℝ} (hV : 0 ≤ V)
    (ht : t ≤ 15 * Real.log w + 2 * V / w) :
    t ≤ (15 * (1 + Real.log 2)) * (1 + Real.log s) + (2 * V) / s := by
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hswR : (s : ℝ) ≤ w := by exact_mod_cast hsw
  have hHalfR : (w : ℝ) ≤ 2 * s := by exact_mod_cast hHalf
  have hLog := Real.log_le_log hwR hHalfR
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hsR.ne'] at hLog
  have hQuotient := div_le_div_of_nonneg_left (show 0 ≤ 2 * V by positivity) hsR hswR
  have hSLog := Real.log_natCast_nonneg s
  have hTwoLog := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  nlinarith [mul_nonneg hSLog hTwoLog]

end PeriodicBands
