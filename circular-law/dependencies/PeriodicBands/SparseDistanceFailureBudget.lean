module

public import PeriodicBands.SparseSupportCount

/-! # Sparse support row-distance failures remain exponentially small

This includes rectangles with one deleted output coordinate, while the
number of possible input supports is still the original width w.
-/

@[expose] public section
noncomputable section
open Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem sparse_distance_failure_exponential {a : ℝ} (ha : 0 < a) :
    ∀ᶠ w : ℕ in atTop, ∀ m k : ℕ, w - 1 ≤ m → k + 1 = sparseMinorDimension w →
      (w.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (m - k : ℕ)))) ≤
        3 * Real.exp (-(a / 4) * w) := by
  have hLogLimit : Tendsto (fun w : ℕ => Real.log (w : ℝ) / w) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hLogSmall := hLogLimit.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < a / 8))
  have hRatioSmall := sparseMinorDimension_ratio_tendsto_zero.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [sparse_support_count_subexponential (by positivity : (0 : ℝ) < a / 8),
    hLogSmall, hRatioSmall, eventually_ge_atTop (2 : ℕ)] with w hCount hLog hRatio hw
  intro m k hm hk
  have hwR : (0 : ℝ) < w := by exact_mod_cast (by omega : 0 < w)
  have hKle : sparseMinorDimension w ≤ w := (sparseMinorDimension_bounds (by omega)).2.1
  have hDim : ((k + 1 : ℕ) : ℝ) ≤ w := by rw [hk]; exact_mod_cast hKle
  have hLinear : (w : ℝ) ≤ Real.exp ((a / 8) * w) := by
    calc
      (w : ℝ) = Real.exp (Real.log (w : ℝ)) := (Real.exp_log hwR).symm
      _ ≤ _ := Real.exp_le_exp.mpr ((div_lt_iff₀ hwR).mp hLog).le
  have hSupports : (w.choose (k + 1) : ℝ) ≤ Real.exp ((a / 8) * w) := by simpa only [hk] using hCount
  have hCoeff := mul_le_mul hSupports (hDim.trans hLinear) (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hHalf : (w : ℝ) / 2 ≤ (w - sparseMinorDimension w : ℕ) := by
    rw [Nat.cast_sub hKle]
    have hR := (div_lt_iff₀ hwR).mp hRatio
    linarith
  have hGap : (w : ℝ) / 2 ≤ (m - k : ℕ) := hHalf.trans (by
    have h : w - sparseMinorDimension w ≤ m - k := by omega
    exact_mod_cast h)
  have hTail : Real.exp (-a * (m - k : ℕ)) ≤ Real.exp (-(a / 2) * w) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hTotal := mul_le_mul hCoeff hTail (Real.exp_pos _).le (by positivity)
  calc
    _ = ((w.choose (k + 1) : ℝ) * (k + 1 : ℕ)) * Real.exp (-a * (m - k : ℕ)) * 3 := by ring
    _ ≤ (Real.exp ((a / 8) * w) * Real.exp ((a / 8) * w)) * Real.exp (-(a / 2) * w) * 3 :=
      mul_le_mul_of_nonneg_right hTotal (by norm_num)
    _ = _ := by
      rw [← Real.exp_add, ← Real.exp_add, mul_comm _ (3 : ℝ)]
      congr 1
      ring

end PeriodicBands
