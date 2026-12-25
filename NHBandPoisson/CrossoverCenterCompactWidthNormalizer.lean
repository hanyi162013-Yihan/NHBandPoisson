module

public import NHBandPoisson.CenteredExponentialFifthMoment
public import NHBandPoisson.CrossoverPositiveRankThreePressure
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Converting the compact Gaussian normalization from the original
width to the ordinary determinant width removes the finite width shift
in the heat likelihood pressure. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 6700000 in
theorem tendsto_crossoverCenterCompactWidthNormalizer
    (k : ℕ) (l : ℕ→ℕ) (W : ℕ→ℝ) (hWidth : Tendsto W atTop atTop)
    {τ : ℝ} (hRatio : Tendsto (fun n ↦ (l n+1:ℝ)/W n) atTop (𝓝 τ)) :
    Tendsto (fun n ↦ (1-(k:ℝ)/W n)^((k:ℝ)^2*(l n:ℝ)/2)) atTop
      (𝓝 (Real.exp (-τ*(k:ℝ)^3/2))) := by
  let x n := (k:ℝ)/W n
  let a n := (k:ℝ)^2*(l n:ℝ)/2
  have hInv : Tendsto (fun n ↦ (W n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hWidth
  have hx : Tendsto x atTop (𝓝 0) := by
    simpa only [x,div_eq_mul_inv,mul_zero] using hInv.const_mul (k:ℝ)
  have hRat : Tendsto (fun n ↦ (l n:ℝ)/W n) atTop (𝓝 τ) := by
    have h := hRatio.sub hInv
    simp only [sub_zero] at h
    refine h.congr fun n ↦ ?_
    rw [add_div,one_div,add_sub_cancel_right]
  have ha (n : ℕ) : 0≤a n := by unfold a; positivity
  have hLin : Tendsto (fun n ↦ a n*x n) atTop (𝓝 (τ*(k:ℝ)^3/2)) := by
    have h := hRat.const_mul ((k:ℝ)^3/2)
    rw [show (k:ℝ)^3/2*τ=τ*(k:ℝ)^3/2 by ring] at h
    refine h.congr fun n ↦ ?_
    unfold a x
    ring
  have hErr : Tendsto (fun n ↦ a n*(Real.log (1-x n)+x n)) atTop (𝓝 0) := by
    have hRate : Tendsto (fun n ↦ 2*(a n*x n)*x n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hLin.const_mul 2).mul hx
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ hRate
    filter_upwards [hWidth.eventually_gt_atTop 0,hx.eventually_le_const (show (0:ℝ)<1/2 by norm_num)]
      with n hWn hn
    have h₀ : 0≤x n := div_nonneg (by positivity) hWn.le
    rw [abs_mul,abs_of_nonneg (ha n)]
    have hTaylor := abs_log_one_sub_add_le_two_sq (x:=x n) (by rwa [abs_of_nonneg h₀])
    exact (mul_le_mul_of_nonneg_left hTaylor (ha n)).trans_eq (by ring)
  have hLog := hErr.sub hLin
  simp only [zero_sub] at hLog
  have hLog' : Tendsto (fun n ↦ a n*Real.log (1-x n)) atTop (𝓝 (-τ*(k:ℝ)^3/2)) := by
    rw [show -(τ*(k:ℝ)^3/2)= -τ*(k:ℝ)^3/2 by ring] at hLog
    refine hLog.congr fun n ↦ ?_
    ring
  refine (Real.continuous_exp.continuousAt.tendsto.comp hLog').congr' ?_
  filter_upwards [hx.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with n hn
  have hBase : 0<1-x n := sub_pos.mpr hn
  change Real.exp (a n*Real.log (1-x n))=(1-x n)^(a n)
  rw [Real.rpow_def_of_pos hBase,mul_comm]

theorem crossoverCenterPositiveCompactPressure_product (k : ℕ) (τ : ℝ) :
    Real.exp (τ*crossoverPositivePressure k 0) *
        (Real.exp (-τ*((k+1:ℕ):ℝ)^3/2) *
          Real.exp (τ*((-14*((k+1:ℕ):ℝ)^3+7*((k+1:ℕ):ℝ))/48+((k+1:ℕ):ℝ)^3/2))) =
      Real.exp (-τ*((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)^2-1)/16) := by
  rw [crossoverPositivePressure_critical,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

end NHBandPoisson
