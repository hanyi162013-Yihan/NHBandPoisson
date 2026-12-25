module

public import PeriodicBands.OriginalWeakInverseGraphVolume

/-! # The bottom-singular-value cost depends only logarithmically on the deformation norm -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem weak_floor_inverse_threshold_log_upper {w : ℕ} (hw : 0 < w)
    {δ : ℝ} (hδ : 0 < δ) (D : Matrix (Fin w) (Fin w) ℂ) :
    Real.log (1 + 1 / weakFloorThreshold δ D) ≤
      Real.log (1 + 1 / δ) + 2 * Real.log 2 + 7 * Real.log w + 2 * Real.log (1 + ‖D‖) := by
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hwSq : (1 : ℝ) ≤ (w : ℝ) ^ 2 := one_le_pow₀ hwOne
  have hNorm : 0 ≤ ‖D‖ := norm_nonneg D
  have hRoot : Real.sqrt (w : ℝ) ≤ w := Real.sqrt_le_self_iff.mpr (Or.inr hwOne)
  let T := 1 + ‖D‖ + (w : ℝ) ^ 2
  let A := (w : ℝ) ^ 7 * (1 + ‖D‖) ^ 2
  have hT : T ≤ 2 * (w : ℝ) ^ 2 * (1 + ‖D‖) := by
    have h := mul_le_mul_of_nonneg_right hwSq hNorm
    dsimp only [T]
    nlinarith
  have hNumerator : (w : ℝ) ^ 2 * Real.sqrt w * T ^ 2 ≤ 4 * A := by
    calc
      _ ≤ (w : ℝ) ^ 3 * (2 * (w : ℝ) ^ 2 * (1 + ‖D‖)) ^ 2 := by
        apply mul_le_mul
        · nlinarith [mul_le_mul_of_nonneg_left hRoot (sq_nonneg (w : ℝ))]
        · exact pow_le_pow_left₀ (by dsimp only [T]; positivity) hT 2
        · positivity
        · positivity
      _ = _ := by dsimp only [A]; ring
  have hA : 1 ≤ A := by
    have hW := one_le_pow₀ hwOne (n := 7)
    have hD := one_le_pow₀ (show 1 ≤ 1 + ‖D‖ by linarith) (n := 2)
    simpa only [one_mul] using mul_le_mul hW hD (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
  have hArg : 1 + 1 / weakFloorThreshold δ D ≤
      4 * (1 + 1 / δ) * (w : ℝ) ^ 7 * (1 + ‖D‖) ^ 2 := by
    have hDiv := div_le_div_of_nonneg_right hNumerator hδ.le
    unfold weakFloorThreshold
    rw [one_div_div]
    calc
      1 + ((w : ℝ) ^ 2 * Real.sqrt w * (1 + ‖D‖ + (w : ℝ) ^ 2) ^ 2) / δ ≤
          1 + 4 * A / δ := add_le_add le_rfl hDiv
      _ ≤ 4 * (1 + 1 / δ) * A := by
        simp only [div_eq_mul_inv]
        nlinarith
      _ = _ := by dsimp only [A]; ring
  have hPos : 0 < weakFloorThreshold δ D := by unfold weakFloorThreshold; positivity
  have hLog := Real.log_le_log (by positivity : 0 < 1 + 1 / weakFloorThreshold δ D) hArg
  rw [Real.log_mul (by positivity : 4 * (1 + 1 / δ) * (w : ℝ) ^ 7 ≠ 0) (by positivity),
    Real.log_mul (by positivity : 4 * (1 + 1 / δ) ≠ 0) (by positivity),
    Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by positivity), Real.log_pow, Real.log_pow] at hLog
  have hFour : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  norm_num only [Nat.cast_ofNat] at hLog
  rw [hFour] at hLog
  linarith

theorem weak_floor_inverse_volume_budget_log_upper {w q : ℕ} (hw : 0 < w)
    {δ c : ℝ} (hδ : 0 < δ) (D : Matrix (Fin w) (Fin w) ℂ) :
    weakFloorInverseVolumeBudget δ c q D ≤
      (q : ℝ) * (Real.log (1 + 1 / δ) + 2 * Real.log 2 + 7 * Real.log w +
        2 * Real.log (1 + ‖D‖)) + (w : ℝ) * (1 + Real.log (1 + 2 / c)) := by
  exact add_le_add (mul_le_mul_of_nonneg_left
    (weak_floor_inverse_threshold_log_upper hw hδ D) (Nat.cast_nonneg q)) le_rfl

end PeriodicBands
