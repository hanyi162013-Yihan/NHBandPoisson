module

public import PeriodicBands.SparseMinorDimension

/-! # The scalar error at the paper's sparse dimension -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem sparseMinorDimension_half_ratio_lower {w : ℕ} (hw : 0 < w) :
    (w : ℝ) / (2 * (1 + Real.log w)) ≤ sparseMinorDimension w := by
  have hLog : 0 ≤ Real.log (w : ℝ) := Real.log_natCast_nonneg w
  have hDen : 0 < 1 + Real.log (w : ℝ) := by linarith
  have hk : (1 : ℝ) ≤ sparseMinorDimension w := by exact_mod_cast (sparseMinorDimension_bounds hw).1
  have hFloor : (w : ℝ) / (1 + Real.log w) < (sparseMinorDimension w : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  apply (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hDen)).mpr
  have hMul := (div_lt_iff₀ hDen).mp hFloor
  nlinarith

theorem sparseMinorDimension_inverse_sqrt_bound {w : ℕ} (hw : 0 < w) :
    1 / Real.sqrt (sparseMinorDimension w : ℝ) ≤
      Real.sqrt 2 * Real.sqrt ((1 + Real.log (w : ℝ)) / w) := by
  have hwPos : (0 : ℝ) < w := by exact_mod_cast hw
  have hkPos : (0 : ℝ) < sparseMinorDimension w := by exact_mod_cast (sparseMinorDimension_bounds hw).1
  have hDen : 0 < 1 + Real.log (w : ℝ) := by linarith [Real.log_natCast_nonneg w]
  have hMul := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 2) hDen)).mp
    (sparseMinorDimension_half_ratio_lower hw)
  have hRecip : 1 / (sparseMinorDimension w : ℝ) ≤ (2 * (1 + Real.log (w : ℝ))) / w := by
    apply (div_le_div_iff₀ hkPos hwPos).mpr
    nlinarith
  have h := Real.sqrt_le_sqrt hRecip
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at h
  have hEq : (2 * (1 + Real.log (w : ℝ))) / w = 2 * ((1 + Real.log (w : ℝ)) / w) := by ring
  rw [hEq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h
  exact h

end PeriodicBands
