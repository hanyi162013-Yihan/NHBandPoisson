module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! # The Gaussian affine fourth-moment ratio has an exact excess identity, including zero variance -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

def gaussianShiftFourthRatio (v a : ℝ) : ℝ :=
  if v + a = 0 then 1 else (a ^ 2 + 6 * a * v + 3 * v ^ 2) / (v + a) ^ 2

theorem gaussian_shift_fourth_ratio_lower {v a : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) :
    1 ≤ gaussianShiftFourthRatio v a := by
  unfold gaussianShiftFourthRatio
  split_ifs with h
  · exact le_rfl
  · apply (le_div_iff₀ (sq_pos_of_ne_zero h)).mpr
    nlinarith [mul_nonneg hv ha, sq_nonneg v]

theorem gaussian_shift_fourth_ratio_upper {v a : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) :
    gaussianShiftFourthRatio v a ≤ 3 := by
  unfold gaussianShiftFourthRatio
  split_ifs with h
  · norm_num
  · apply (div_le_iff₀ (sq_pos_of_ne_zero h)).mpr
    nlinarith [sq_nonneg a]

theorem gaussian_shift_fourth_ratio_excess {v a : ℝ} (hv : 0 ≤ v) (ha : 0 ≤ a) :
    (gaussianShiftFourthRatio v a - 1) * (v + a) ^ 2 = 2 * v ^ 2 + 4 * a * v := by
  unfold gaussianShiftFourthRatio
  split_ifs with h
  · have hv0 : v = 0 := by linarith
    have ha0 : a = 0 := by linarith
    simp [hv0, ha0]
  · field_simp
    <;> ring

end PeriodicBands
