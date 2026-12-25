module

public import PeriodicBands.InverseRowGramQuantile

/-! # The half-deletion scale in (C.28)

Deleting floor(j/2) rows leaves j-floor(j/2) small singular values and a
row-distance gap floor(j/2)+1. Their product is at least j^2/4.
-/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem half_deletion_gap_product (j : ℕ) :
    (j : ℝ) ^ 2 ≤ 4 * ((j - j / 2 : ℕ) : ℝ) * ((j / 2 + 1 : ℕ) : ℝ) := by
  have hHalf : 2 * (j / 2) ≤ j := Nat.mul_div_le j 2
  have hUpper : j ≤ 2 * (j / 2) + 1 := by omega
  have hSub : ((j - j / 2 : ℕ) : ℝ) = (j : ℝ) - (j / 2 : ℕ) := Nat.cast_sub (by omega)
  have hOne : (j : ℝ) / 2 ≤ ((j - j / 2 : ℕ) : ℝ) := by
    rw [hSub]
    have h : (2 : ℝ) * (j / 2 : ℕ) ≤ j := by exact_mod_cast hHalf
    linarith
  have hTwo : (j : ℝ) / 2 ≤ ((j / 2 + 1 : ℕ) : ℝ) := by
    have h : (j : ℝ) ≤ 2 * (j / 2 : ℕ) + 1 := by exact_mod_cast hUpper
    push_cast
    linarith
  have h := mul_le_mul hOne hTwo (by positivity : (0 : ℝ) ≤ (j : ℝ) / 2) (Nat.cast_nonneg _)
  nlinarith

theorem half_deletion_trace_quantile_scale {w j : ℕ} (hw : 0 < w) {a s T : ℝ}
    (ha : 0 < a) (hs : 0 ≤ s)
    (hQuantile : ((j - j / 2 : ℕ) : ℝ) ≤ T * s ^ 2)
    (hTrace : T ≤ (w : ℝ) ^ 2 / (a ^ 2 * ((j / 2 + 1 : ℕ) : ℝ))) :
    a * j / (2 * w) ≤ s := by
  have hwR : (0 : ℝ) < w := by exact_mod_cast hw
  have hGap : (0 : ℝ) < (j / 2 + 1 : ℕ) := by positivity
  have hDen : 0 < a ^ 2 * ((j / 2 + 1 : ℕ) : ℝ) := mul_pos (sq_pos_of_pos ha) hGap
  have hQ := hQuantile.trans (mul_le_mul_of_nonneg_right hTrace (sq_nonneg s))
  have hMul := (le_div_iff₀ hDen).mp (by
    simpa only [div_mul_eq_mul_div] using hQ)
  have hGeo := mul_le_mul_of_nonneg_left (half_deletion_gap_product j) (sq_nonneg a)
  have hSq : (a * j) ^ 2 ≤ (2 * w * s) ^ 2 := by nlinarith
  have hRoot : a * j ≤ 2 * w * s := le_of_sq_le_sq hSq (by positivity)
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * w)).mpr (by simpa [mul_comm] using hRoot)

end PeriodicBands
