module

public import PeriodicBands.SparseMinorDimension
public import PeriodicBands.BinomialSupportEntropy
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The prescribed sparse supports have subexponential cardinality -/

@[expose] public section
noncomputable section
open Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem sparseMinorDimension_ratio_tendsto_zero :
    Tendsto (fun w : ℕ => (sparseMinorDimension w : ℝ) / w) atTop (nhds 0) := by
  have hLog : Tendsto (fun w : ℕ => Real.log (w : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hDen : Tendsto (fun w : ℕ => 1 + Real.log (w : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop hLog
  have hInv : Tendsto (fun w : ℕ => 1 / (1 + Real.log (w : ℝ))) atTop (nhds 0) := by
    convert (tendsto_inv_atTop_zero.comp hDen) using 1
    funext w
    exact one_div _
  apply squeeze_zero (fun w => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_ hInv
  intro w
  by_cases hw : w = 0
  · simp only [hw, Nat.cast_zero, div_zero, Real.log_zero, add_zero, div_one, zero_le_one]
  · have hwPos : 0 < w := Nat.pos_of_ne_zero hw
    have hwReal : 0 < (w : ℝ) := by exact_mod_cast hwPos
    have hNonneg : 0 ≤ (w : ℝ) / (1 + Real.log w) := by positivity
    have hFloor : (sparseMinorDimension w : ℝ) ≤ (w : ℝ) / (1 + Real.log w) := Nat.floor_le hNonneg
    apply (div_le_iff₀ hwReal).mpr
    convert hFloor using 1 <;> ring

theorem sparse_support_count_subexponential {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, (w.choose (sparseMinorDimension w) : ℝ) ≤ Real.exp (ε * w) := by
  have hEntropy := sparse_support_entropy_tendsto_zero sparseMinorDimension_ratio_tendsto_zero
  have hSmall : ∀ᶠ w : ℕ in atTop,
      ((sparseMinorDimension w : ℝ) / w) *
        (1 - Real.log ((sparseMinorDimension w : ℝ) / w)) < ε :=
    hEntropy.eventually (gt_mem_nhds hε)
  filter_upwards [hSmall, eventually_ge_atTop (1 : ℕ)] with w hSmall hw
  have hwPos : 0 < w := hw
  have hBounds := sparseMinorDimension_bounds hwPos
  apply (binomial_support_entropy_bound hwPos hBounds.1 hBounds.2.1).trans
  apply Real.exp_le_exp.mpr
  have hMul := mul_le_mul_of_nonneg_right hSmall.le (Nat.cast_nonneg w : (0 : ℝ) ≤ w)
  have hwReal : (w : ℝ) ≠ 0 := by exact_mod_cast hwPos.ne'
  convert hMul using 1 <;> field_simp <;> ring

end PeriodicBands
