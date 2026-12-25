module

public import PeriodicBands.BinomialSupportEntropy
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # A sufficiently small fixed linear fraction of columns has a small exponential counting cost -/

@[expose] public section
noncomputable section
open Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def linearSupportEntropyRate (M : ℕ) : ℝ := (1 + Real.log (2 * (M : ℝ))) / M

theorem linear_support_entropy_rate_tendsto :
    Tendsto linearSupportEntropyRate atTop (nhds 0) := by
  have hCast : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hConst : Tendsto (fun M : ℕ => (1 + Real.log 2) / M) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hCast
  have hLog : Tendsto (fun M : ℕ => Real.log (M : ℝ) / M) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hCast
  have hEq : linearSupportEntropyRate = fun M : ℕ => (1 + Real.log 2) / M + Real.log (M : ℝ) / M := by
    funext M
    unfold linearSupportEntropyRate
    by_cases hM : M = 0
    · simp only [hM, Nat.cast_zero, mul_zero, Real.log_zero, add_zero, div_zero]
    · rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Nat.cast_ne_zero.mpr hM)]
      ring
  rw [hEq]
  simpa only [add_zero] using hConst.add hLog

theorem linear_support_entropy_bound {M w : ℕ} (hMOne : 1 ≤ M) (hW : M ≤ w) :
    (w.choose (w / M) : ℝ) ≤ Real.exp (linearSupportEntropyRate M * w) := by
  let k := w / M
  have hM : 0 < M := by omega
  have hk : 0 < k := Nat.div_pos hW hM
  have hw : 0 < w := hM.trans_le hW
  have hDecomp := Nat.mod_add_div w M
  have hMod := Nat.mod_lt w hM
  have hMul : M * k ≤ w := by dsimp only [k]; omega
  have hTwice : w ≤ 2 * M * k := by dsimp only [k] at *; nlinarith
  have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hMulR : (M : ℝ) * k ≤ w := by exact_mod_cast hMul
  have hTwiceR : (w : ℝ) ≤ 2 * M * k := by exact_mod_cast hTwice
  have hUpper : (k : ℝ) ≤ (w : ℝ) / M := (le_div_iff₀ hMR).mpr (by simpa only [mul_comm] using hMulR)
  have hRatio : (w : ℝ) / k ≤ 2 * M := (div_le_iff₀ hkR).mpr hTwiceR
  have hLog := Real.log_le_log (div_pos hwR hkR) hRatio
  have hMOneR : (1 : ℝ) ≤ M := by exact_mod_cast hMOne
  have hCoeff : 0 ≤ 1 + Real.log (2 * (M : ℝ)) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have hLogId : 1 - Real.log ((k : ℝ) / w) = 1 + Real.log ((w : ℝ) / k) := by
    rw [Real.log_div hkR.ne' hwR.ne', Real.log_div hwR.ne' hkR.ne']
    ring
  have hExponent : (k : ℝ) * (1 - Real.log ((k : ℝ) / w)) ≤ linearSupportEntropyRate M * w := by
    rw [hLogId]
    calc
      _ ≤ (k : ℝ) * (1 + Real.log (2 * (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hLog) hkR.le
      _ ≤ ((w : ℝ) / M) * (1 + Real.log (2 * (M : ℝ))) := mul_le_mul_of_nonneg_right hUpper hCoeff
      _ = _ := by unfold linearSupportEntropyRate; ring
  exact (binomial_support_entropy_bound hw hk (Nat.div_le_self w M)).trans (Real.exp_le_exp.mpr hExponent)

end PeriodicBands
