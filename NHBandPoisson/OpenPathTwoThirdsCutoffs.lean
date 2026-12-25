module

public import NHBandPoisson.OpenPathCenteredWidthCutoff

/-! The twelfth-root cutoff controls the central approximation, and its
square is the entrance to the far tail in the two-thirds width range. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def openPathTwelfthRootCutoff (W : ℝ) : ℝ := W ^ (1 / 12 : ℝ)

theorem openPathTwelfthRootCutoff_pow {W : ℝ} (hW : 0 ≤ W) (j : ℕ) :
    openPathTwelfthRootCutoff W ^ j = W ^ ((j : ℝ) / 12) := by
  unfold openPathTwelfthRootCutoff
  rw [← Real.rpow_mul_natCast hW]
  congr 1
  ring

theorem openPathTwelfthRootCutoff_pow_twelve {W : ℝ} (hW : 0 ≤ W) : openPathTwelfthRootCutoff W ^ 12 = W := by
  rw [openPathTwelfthRootCutoff_pow hW]
  norm_num

theorem openPathTwelfthRootCutoff_pow_six {W : ℝ} (hW : 0 ≤ W) :
    openPathTwelfthRootCutoff W ^ 6 = Real.sqrt W := by
  rw [openPathTwelfthRootCutoff_pow hW, Real.sqrt_eq_rpow]
  norm_num

theorem openPathTwelfthRootCutoff_pow_eight {W : ℝ} (hW : 0 ≤ W) :
    openPathTwelfthRootCutoff W ^ 8 = W ^ (2 / 3 : ℝ) := by
  rw [openPathTwelfthRootCutoff_pow hW]
  norm_num

theorem tendsto_openPathTwelfthRootCutoff {W : ℕ → ℝ} (hW : Tendsto W atTop atTop) :
    Tendsto (fun n ↦ openPathTwelfthRootCutoff (W n)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1 / 12 : ℝ))).comp hW

theorem one_le_openPathTwelfthRootCutoff {W : ℝ} (hW : 1 ≤ W) : 1 ≤ openPathTwelfthRootCutoff W :=
  Real.one_le_rpow hW (by norm_num)

theorem tendsto_width_pow_mul_exp_neg_cutoff_sq_of_pow {W T : ℕ → ℝ}
    (hT : ∀ n, 1 ≤ T n) (hTL : Tendsto T atTop atTop)
    (d : ℕ) (hPow : ∀ n, (T n ^ 2) ^ d = W n)
    (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ W n ^ j * Real.exp (-(b * T n ^ 2))) atTop (𝓝 0) := by
  have hUL : Tendsto (fun n ↦ T n ^ 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_self_pow₀ (hT n) (by norm_num : (2 : ℕ) ≠ 0)) hTL
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((d * j : ℕ) : ℝ) b hb).comp hUL
  refine h.congr fun n ↦ ?_
  change (T n ^ 2) ^ ((d * j : ℕ) : ℝ) * Real.exp (-b * T n ^ 2) = _
  rw [Real.rpow_natCast, pow_mul, hPow, neg_mul]

theorem tendsto_length_div_width_of_twoThirdsWidth (m : ℕ → ℕ) (W : ℕ → ℝ)
    (hW : ∀ n, 1 ≤ W n)
    (hScale : Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / W n ^ (2 / 3 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((m n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hW n)))
    (fun n ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hW n)) _)
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (hW n) (by norm_num : (2 / 3 : ℝ) ≤ 1)))
    hScale

end NHBandPoisson
