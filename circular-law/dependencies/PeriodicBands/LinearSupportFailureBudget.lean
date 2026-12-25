module

public import PeriodicBands.LinearSupportEntropy

/-! # Linear-size support counting preserves an exponentially small column-distance failure budget -/

@[expose] public section
noncomputable section
open Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem linear_support_dimension_bounds {M w : ℕ} (hM : 0 < M) (hW : M ≤ w) :
    0 < w / M ∧ w / M ≤ w ∧ M * (w / M) ≤ w ∧ w ≤ 2 * M * (w / M) := by
  have hk := Nat.div_pos hW hM
  have hDecomp := Nat.mod_add_div w M
  have hMod := Nat.mod_lt w hM
  exact ⟨hk, Nat.div_le_self w M, by omega, by nlinarith⟩

theorem linear_support_width_ratio_bound {M w : ℕ} (hM : 0 < M) (hW : M ≤ w) :
    (w : ℝ) / (w / M : ℕ) ≤ 2 * M := by
  have h := linear_support_dimension_bounds hM hW
  apply (div_le_iff₀ (Nat.cast_pos.mpr h.1)).mpr
  exact_mod_cast h.2.2.2

theorem linear_support_inverse_sqrt_bound {M w : ℕ} (hM : 0 < M) (hW : M ≤ w) :
    1 / Real.sqrt (w / M : ℕ) ≤ Real.sqrt (2 * (M : ℝ)) / Real.sqrt (w : ℝ) := by
  have h := linear_support_dimension_bounds hM hW
  have hReal : (w : ℝ) ≤ (2 * (M : ℝ)) * (w / M : ℕ) := by exact_mod_cast h.2.2.2
  have hSqrt := Real.sqrt_le_sqrt hReal
  rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * M)] at hSqrt
  apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr h.1))
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hM.trans_le hW)))).mpr
  simpa only [one_mul] using hSqrt

theorem linear_support_distance_failure_exponential {a : ℝ} (ha : 0 < a) :
    ∃ M : ℕ, 4 ≤ M ∧ ∀ᶠ w : ℕ in atTop, ∀ m k : ℕ,
      w - 1 ≤ m → k + 1 = w / M →
      (w.choose (k + 1) : ℝ) * ((k + 1 : ℕ) * (3 * Real.exp (-a * (m - k : ℕ)))) ≤
        3 * Real.exp (-(a / 4) * w) := by
  have hSmall := linear_support_entropy_rate_tendsto.eventually
    (eventually_lt_nhds (by positivity : (0 : ℝ) < a / 8))
  obtain ⟨M, hRate, hM⟩ := (hSmall.and (eventually_ge_atTop 4)).exists
  refine ⟨M, hM, ?_⟩
  have hLogLimit : Tendsto (fun w : ℕ => Real.log (w : ℝ) / w) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hLogSmall := hLogLimit.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < a / 8))
  filter_upwards [hLogSmall, eventually_ge_atTop (max M 2)] with w hLog hw
  intro m k hm hk
  have hwM : M ≤ w := (le_max_left M 2).trans hw
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr (by omega)
  have hBounds := linear_support_dimension_bounds (by omega : 0 < M) hwM
  have hDim : ((k + 1 : ℕ) : ℝ) ≤ w := by rw [hk]; exact_mod_cast hBounds.2.1
  have hLinear : (w : ℝ) ≤ Real.exp ((a / 8) * w) := by
    calc
      _ = Real.exp (Real.log (w : ℝ)) := (Real.exp_log hwR).symm
      _ ≤ _ := Real.exp_le_exp.mpr ((div_lt_iff₀ hwR).mp hLog).le
  have hSupports : (w.choose (k + 1) : ℝ) ≤ Real.exp ((a / 8) * w) := by
    rw [hk]
    apply (linear_support_entropy_bound (by omega : 1 ≤ M) hwM).trans
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hRate.le (Nat.cast_nonneg w))
  have hCoeff := mul_le_mul hSupports (hDim.trans hLinear) (Nat.cast_nonneg _) (Real.exp_pos _).le
  have hHalf : 2 * (w / M) ≤ w :=
    (Nat.mul_le_mul_right (w / M) (show 2 ≤ M by omega)).trans hBounds.2.2.1
  have hGapNat : w ≤ 2 * (m - k) := by omega
  have hGapReal : (w : ℝ) ≤ 2 * (m - k : ℕ) := by exact_mod_cast hGapNat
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
