module

public import NHBandPoisson.OpenPathTwoThirdsCutoffs
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Logarithmic central and wider cutoffs for paths of length
little-o of width divided by the squared logarithm of width. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def openPathLogCubeCutoff (W : ℝ) : ℝ :=
  min (Real.sqrt W) (max 1 (Real.sqrt (144 * Real.log W)))

def openPathLogOuterCutoff (W : ℝ) : ℝ :=
  max (openPathLogCubeCutoff W) (Real.sqrt W / openPathLogCubeCutoff W)

theorem one_le_openPathLogCubeCutoff {W : ℝ} (hW : 1 ≤ W) : 1 ≤ openPathLogCubeCutoff W :=
  le_min (Real.one_le_sqrt.mpr hW) (le_max_left _ _)

theorem openPathLogCubeCutoff_le_sqrt (W : ℝ) : openPathLogCubeCutoff W ≤ Real.sqrt W :=
  min_le_left _ _

theorem openPathLogCubeCutoff_le_outerCutoff (W : ℝ) :
    openPathLogCubeCutoff W ≤ openPathLogOuterCutoff W := le_max_left _ _

theorem openPathLogOuterCutoff_le_sqrt {W : ℝ} (hW : 1 ≤ W) :
    openPathLogOuterCutoff W ≤ Real.sqrt W :=
  max_le (openPathLogCubeCutoff_le_sqrt W)
    (div_le_self (Real.sqrt_nonneg _) (one_le_openPathLogCubeCutoff hW))

theorem eventually_openPathLogCubeCutoff_eq {W : ℕ → ℝ} (hW : Tendsto W atTop atTop) :
    ∀ᶠ n in atTop, openPathLogCubeCutoff (W n) = Real.sqrt (144 * Real.log (W n)) := by
  have hLog := Real.tendsto_log_atTop.comp hW
  have h := ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hW).const_mul 144
  simp only [Function.comp_def, Real.rpow_one, mul_zero] at h
  filter_upwards [hLog.eventually_ge_atTop 1, hW.eventually_gt_atTop 0,
    h.eventually (Iio_mem_nhds zero_lt_one)] with n hL hWn hn
  change 1 ≤ Real.log (W n) at hL
  have hEq : 144 * Real.log (W n) / W n < 1 := by
    rw [mul_div_assoc]
    exact hn
  unfold openPathLogCubeCutoff
  rw [max_eq_right (Real.one_le_sqrt.mpr (by linarith only [hL])),
    min_eq_right (Real.sqrt_le_sqrt (by simpa only [one_mul] using ((div_lt_iff₀ hWn).mp hEq).le))]

theorem tendsto_openPathLogCubeCutoff {W : ℕ → ℝ} (hW : Tendsto W atTop atTop) :
    Tendsto (fun n ↦ openPathLogCubeCutoff (W n)) atTop atTop :=
  (Real.tendsto_sqrt_atTop.comp ((Real.tendsto_log_atTop.comp hW).const_mul_atTop
    (by norm_num : (0 : ℝ) < 144))).congr' (EventuallyEq.symm (eventually_openPathLogCubeCutoff_eq hW))

theorem tendsto_openPathLogCubeCutoff_pow_div_sqrt {W : ℕ → ℝ} (hW : Tendsto W atTop atTop) (j : ℕ) :
    Tendsto (fun n ↦ openPathLogCubeCutoff (W n) ^ j / Real.sqrt (W n)) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (j : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
    hW).const_mul ((144 : ℝ) ^ j)
  simp only [Function.comp_def, Real.rpow_natCast, ← Real.sqrt_eq_rpow, mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hW.eventually_ge_atTop 1] with n hn
    exact div_nonneg (pow_nonneg (zero_le_one.trans (one_le_openPathLogCubeCutoff hn)) _) (Real.sqrt_nonneg _)
  · filter_upwards [eventually_openPathLogCubeCutoff_eq hW,
      (Real.tendsto_log_atTop.comp hW).eventually_ge_atTop 1] with n hn hL
    change 1 ≤ Real.log (W n) at hL
    rw [hn, ← mul_div_assoc, ← mul_pow]
    have h₁ : 1 ≤ 144 * Real.log (W n) := by linarith only [hL]
    have h₂ : Real.sqrt (144 * Real.log (W n)) ≤ 144 * Real.log (W n) :=
      (Real.sqrt_le_left (zero_le_one.trans h₁)).mpr (le_self_pow₀ h₁ (by norm_num))
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) h₂ _) (Real.sqrt_nonneg _)

theorem eventually_openPathLogOuterCutoff_eq {W : ℕ → ℝ} (hW : Tendsto W atTop atTop) :
    ∀ᶠ n in atTop, openPathLogOuterCutoff (W n) =
      Real.sqrt (W n) / openPathLogCubeCutoff (W n) := by
  filter_upwards [hW.eventually_ge_atTop 1,
    (tendsto_openPathLogCubeCutoff_pow_div_sqrt hW 2).eventually (Iio_mem_nhds zero_lt_one)] with n hn h₂
  have hs : 0 < Real.sqrt (W n) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hn)
  have hT : 0 < openPathLogCubeCutoff (W n) := zero_lt_one.trans_le (one_le_openPathLogCubeCutoff hn)
  unfold openPathLogOuterCutoff
  apply max_eq_right
  refine (le_div_iff₀ hT).mpr ?_
  rw [← pow_two]
  have hh := ((div_lt_iff₀ hs).mp h₂).le
  simpa only [one_mul] using hh

theorem tendsto_openPathLogOuterCutoff_div_sqrt {W : ℕ → ℝ} (hW : Tendsto W atTop atTop) :
    Tendsto (fun n ↦ openPathLogOuterCutoff (W n) / Real.sqrt (W n)) atTop (𝓝 0) := by
  refine (tendsto_inv_atTop_zero.comp (tendsto_openPathLogCubeCutoff hW)).congr' ?_
  filter_upwards [eventually_openPathLogOuterCutoff_eq hW, hW.eventually_ge_atTop 1] with n hn hw
  change (openPathLogCubeCutoff (W n))⁻¹ = _
  rw [hn]
  field_simp [(zero_lt_one.trans_le (one_le_openPathLogCubeCutoff hw)).ne',
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hw)).ne']
  
theorem tendsto_width_pow_mul_exp_neg_cutoff_sq_of_log_le {W T : ℕ → ℝ}
    (hW : Tendsto W atTop atTop) (j : ℕ) {b : ℝ}
    (h : ∀ᶠ n in atTop, ((j + 1 : ℕ) : ℝ) * Real.log (W n) ≤ b * T n ^ 2) :
    Tendsto (fun n ↦ W n ^ j * Real.exp (-(b * T n ^ 2))) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero.comp hW)
  · filter_upwards [hW.eventually_ge_atTop 0] with n hn
    exact mul_nonneg (pow_nonneg hn _) (Real.exp_pos _).le
  · filter_upwards [h, hW.eventually_gt_atTop 0] with n hn hw
    change _ ≤ (W n)⁻¹
    calc
      _ ≤ W n ^ j * Real.exp (-(((j + 1 : ℕ) : ℝ) * Real.log (W n))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hn)) (pow_nonneg hw.le _)
      _ = _ := by
        rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hw, pow_succ]
        field_simp [hw.ne']

theorem tendsto_width_pow_mul_exp_neg_openPathLogCubeCutoff_sq {W : ℕ → ℝ}
    (hW : Tendsto W atTop atTop) (j : ℕ) {b : ℝ} (hb : ((j + 1 : ℕ) : ℝ) ≤ 144 * b) :
    Tendsto (fun n ↦ W n ^ j * Real.exp (-(b * openPathLogCubeCutoff (W n) ^ 2))) atTop (𝓝 0) := by
  apply tendsto_width_pow_mul_exp_neg_cutoff_sq_of_log_le hW j
  filter_upwards [eventually_openPathLogCubeCutoff_eq hW, hW.eventually_ge_atTop 1] with n hn hw
  have hL := Real.log_nonneg hw
  rw [hn, Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right hb hL).trans_eq (by ring)

theorem tendsto_width_pow_mul_exp_neg_openPathLogOuterCutoff_sq {W : ℕ → ℝ}
    (hW : Tendsto W atTop atTop) (j : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun n ↦ W n ^ j * Real.exp (-(b * openPathLogOuterCutoff (W n) ^ 2))) atTop (𝓝 0) := by
  let T (n : ℕ) := openPathLogCubeCutoff (W n)
  let V (n : ℕ) := openPathLogOuterCutoff (W n)
  have hv : Tendsto V atTop atTop := tendsto_atTop_mono
    (fun n ↦ openPathLogCubeCutoff_le_outerCutoff (W n)) (tendsto_openPathLogCubeCutoff hW)
  apply tendsto_width_pow_mul_exp_neg_cutoff_sq_of_log_le hW j
  filter_upwards [eventually_openPathLogCubeCutoff_eq hW, eventually_openPathLogOuterCutoff_eq hW,
    (Real.tendsto_log_atTop.comp hW).eventually_ge_atTop 0, hW.eventually_ge_atTop 1,
    (tendsto_openPathLogCubeCutoff_pow_div_sqrt hW 3).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 144)),
    hv.eventually_ge_atTop (((j + 1 : ℕ) : ℝ) / b)] with n hn hV hL hw h₃ hV'
  have hs : 0 < Real.sqrt (W n) := Real.sqrt_pos.mpr (zero_lt_one.trans_le hw)
  have hT : 0 < T n := zero_lt_one.trans_le (one_le_openPathLogCubeCutoff hw)
  have hT₂ : T n ^ 2 = 144 * Real.log (W n) := by
    unfold T
    rw [hn, Real.sq_sqrt (mul_nonneg (by norm_num) (Real.log_nonneg hw))]
  have hVL : Real.log (W n) ≤ V n := by
    change _ ≤ openPathLogOuterCutoff (W n)
    rw [hV]
    change _ ≤ Real.sqrt (W n) / T n
    apply (le_div_iff₀ hT).mpr
    have hh := ((div_lt_iff₀ hs).mp h₃).le
    change T n ^ 3 ≤ 144 * Real.sqrt (W n) at hh
    rw [pow_succ, hT₂] at hh
    nlinarith only [hh]
  have hC : ((j + 1 : ℕ) : ℝ) ≤ b * V n :=
    ((div_le_iff₀ hb).mp hV').trans_eq (mul_comm _ _)
  have hV₀ : 0 ≤ V n := (zero_lt_one.trans_le ((one_le_openPathLogCubeCutoff hw).trans
    (openPathLogCubeCutoff_le_outerCutoff (W n)))).le
  exact (mul_le_mul hC hVL (Real.log_nonneg hw) (mul_nonneg hb.le hV₀)).trans_eq (by ring)

end NHBandPoisson
