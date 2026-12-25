module

public import NHBandPoisson.PoissonSwitchBridgeEnergyRawLaws
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The exact hyperbolic transform gives the leading logarithm
for large Laplace parameters. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

private theorem tendsto_log_sinh_div_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.sinh x)/x) atTop (𝓝 1) := by
  have hExp : Tendsto (fun x : ℝ ↦ Real.exp (-2*x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))
  have hArg : Tendsto (fun x : ℝ ↦ 1-Real.exp (-2*x)) atTop (𝓝 1) := by
    simpa only [sub_zero] using hExp.const_sub (1:ℝ)
  have hLog : Tendsto (fun x : ℝ ↦ Real.log (1-Real.exp (-2*x))) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hArg
    rw [Real.log_one] at h
    exact h
  have hRem : Tendsto (fun x : ℝ ↦ (Real.log (1-Real.exp (-2*x))-Real.log 2)/x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using (hLog.sub_const (Real.log 2)).mul tendsto_inv_atTop_zero
  refine ((hRem.const_add (1:ℝ)).congr' ?_).trans_eq (by simp)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have h₁ : 0 < 1-Real.exp (-2*x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hE : Real.exp x*Real.exp (-2*x) = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
  have hS : Real.sinh x = Real.exp x*(1-Real.exp (-2*x))/2 := by
    rw [Real.sinh_eq,mul_sub,mul_one,hE]
  rw [hS,Real.log_div (mul_pos (Real.exp_pos _) h₁).ne' (by norm_num),
    Real.log_mul (Real.exp_pos _).ne' h₁.ne',Real.log_exp]
  field_simp [hx.ne']
  ring

namespace PlanarPoissonSample

theorem tendsto_log_poissonSwitchBridgeEnergyLaplace_sq_div_atTop :
    Tendsto (fun s : ℝ ↦ Real.log (poissonSwitchBridgeEnergyLaplace (s^2))/s) atTop
      (𝓝 (-(Real.sqrt (2*poissonSwitchVarianceRate))/2)) := by
  let k := Real.sqrt (2*poissonSwitchVarianceRate)
  have hk : 0 < k := Real.sqrt_pos.mpr (by positivity [poissonSwitchVarianceRate_pos])
  have hAt : Tendsto (fun s : ℝ ↦ k*s) atTop atTop := tendsto_id.const_mul_atTop hk
  have hLog : Tendsto (fun x : ℝ ↦ Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hT := ((hLog.comp hAt).sub (tendsto_log_sinh_div_atTop.comp hAt)).const_mul (k/2)
  have hLim : k/2*((0:ℝ)-1) = -k/2 := by ring
  rw [hLim] at hT
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have hks : 0 < k*s := mul_pos hk hs
  have hS : Real.sqrt (2*s^2*poissonSwitchVarianceRate) = k*s := by
    rw [show 2*s^2*poissonSwitchVarianceRate = (2*poissonSwitchVarianceRate)*s^2 by ring,
      Real.sqrt_mul (by positivity [poissonSwitchVarianceRate_pos]),Real.sqrt_sq hs.le]
  have hSinh : 0 < Real.sinh (k*s) := Real.sinh_pos_iff.mpr hks
  change k/2*(Real.log (k*s)/(k*s)-Real.log (Real.sinh (k*s))/(k*s)) = _
  rw [poissonSwitchBridgeEnergyLaplace,ite_eq_right (pow_ne_zero _ hs.ne'),hS,
    Real.log_sqrt (div_nonneg hks.le hSinh.le),Real.log_div hks.ne' hSinh.ne']
  field_simp [hk.ne',hs.ne']

end PlanarPoissonSample

end NHBandPoisson
