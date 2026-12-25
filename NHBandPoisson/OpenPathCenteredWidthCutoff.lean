module

public import NHBandPoisson.OpenPathCenteredSignedComparison
public import NHBandPoisson.OpenPathCompensatedSqrtWidth

/-! The tenth-root cutoff balances the centered log-error fluctuations
with the geometry of the compensated open shells. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson

def openPathTenthRootCutoff (W : ℝ) : ℝ := W ^ (1 / 10 : ℝ)

theorem openPathTenthRootCutoff_pow {W : ℝ} (hW : 0 ≤ W) (j : ℕ) :
    openPathTenthRootCutoff W ^ j = W ^ ((j : ℝ) / 10) := by
  unfold openPathTenthRootCutoff
  rw [← Real.rpow_mul_natCast hW]
  congr 1
  ring

theorem openPathTenthRootCutoff_pow_ten {W : ℝ} (hW : 0 ≤ W) :
    openPathTenthRootCutoff W ^ 10 = W := by
  rw [openPathTenthRootCutoff_pow hW]
  norm_num

theorem openPathTenthRootCutoff_pow_five {W : ℝ} (hW : 0 ≤ W) :
    openPathTenthRootCutoff W ^ 5 = Real.sqrt W := by
  rw [openPathTenthRootCutoff_pow hW, Real.sqrt_eq_rpow]
  norm_num

theorem openPathTenthRootCutoff_pow_six {W : ℝ} (hW : 0 ≤ W) :
    openPathTenthRootCutoff W ^ 6 = W ^ (3 / 5 : ℝ) := by
  rw [openPathTenthRootCutoff_pow hW]
  norm_num

theorem tendsto_openPathTenthRootCutoff {W : ℕ → ℝ} (hW : Tendsto W atTop atTop) :
    Tendsto (fun n ↦ openPathTenthRootCutoff (W n)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : 0 < (1 / 10 : ℝ))).comp hW

theorem one_le_openPathTenthRootCutoff {W : ℝ} (hW : 1 ≤ W) : 1 ≤ openPathTenthRootCutoff W :=
  Real.one_le_rpow hW (by norm_num)

theorem tendsto_length_div_width_of_threeFifthsWidth (k : ℕ → ℕ) (W : ℕ → ℝ)
    (hW : ∀ n, 1 ≤ W n)
    (hScale : Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n ^ (3 / 5 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ((k n + 1 : ℕ) : ℝ) / W n) atTop (𝓝 0) :=
  squeeze_zero (fun n ↦ div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (hW n)))
    (fun n ↦ div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (hW n)) _)
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (hW n) (by norm_num : (3 / 5 : ℝ) ≤ 1)))
    hScale

theorem tendsto_width_pow_mul_exp_neg_openPathTenthRootCutoff_sq (W : ℕ → ℝ)
    (hW : ∀ n, 1 ≤ W n) (hWidth : Tendsto W atTop atTop) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ (W n) ^ j * Real.exp (-(b * openPathTenthRootCutoff (W n) ^ 2))) atTop (𝓝 0) := by
  let T (n : ℕ) := openPathTenthRootCutoff (W n)
  let u (n : ℕ) := T n ^ 2
  have hTL : Tendsto T atTop atTop := tendsto_openPathTenthRootCutoff hWidth
  have hUL : Tendsto u atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_self_pow₀ (one_le_openPathTenthRootCutoff (hW n))
      (by norm_num : (2 : ℕ) ≠ 0)) hTL
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((5 * j : ℕ) : ℝ) b hb).comp hUL
  refine h.congr fun n ↦ ?_
  change u n ^ ((5 * j : ℕ) : ℝ) * Real.exp (-b * u n) = W n ^ j * Real.exp (-(b * u n))
  have hPow : u n ^ 5 = W n := by
    unfold u
    rw [← pow_mul, openPathTenthRootCutoff_pow_ten (zero_le_one.trans (hW n))]
  rw [Real.rpow_natCast, pow_mul, hPow, neg_mul]

end NHBandPoisson
