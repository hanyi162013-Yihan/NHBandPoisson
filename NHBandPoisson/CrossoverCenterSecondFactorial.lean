module

public import NHBandPoisson.CrossoverStationaryDiskCount

/-! The calibrated (L^2) disk limit gives the normalized second
factorial moment used for pair multiplier calibration. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace NHBandPoisson

theorem tendsto_crossover_diskSecondFactorial_of_L2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (K : ℝ→Ω→ℝ) (hK : ∀ R,MemLp (K R) 2 μ)
    (hMean : ∀ R>0,(∫ x,K R x ∂μ)=R^2)
    (hLimit : Tendsto (fun R : ℝ ↦ (R^2)⁻¹ • (hK R).toLp (K R)) atTop
      (𝓝 (Lp.const 2 μ (1:ℝ)))) :
    Tendsto (fun s : ℝ ↦ (∫ x,K (Real.sqrt s) x*(K (Real.sqrt s) x-1) ∂μ)/s^2)
      atTop (𝓝 1) := by
  let C (R : ℝ) := (R^2)⁻¹ • (hK R).toLp (K R)
  have hOne : ‖Lp.const 2 μ (1:ℝ)‖=1 := by
    rw [Lp.norm_const' 2 μ (1:ℝ) (by norm_num) (by simp)]
    simp [Measure.real]
  have hSecond (R : ℝ) :
      ‖C R‖^2=(∫ x,K R x^2 ∂μ)/R^4 := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,← integral_div]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_smul ((R^2)⁻¹) ((hK R).toLp (K R)),(hK R).coeFn_toLp] with x h₁ h₂
    have hC : C R x=(R^2)⁻¹*K R x := by
      change ((R^2)⁻¹ • (hK R).toLp (K R)) x=_
      rw [h₁,Pi.smul_apply,h₂,smul_eq_mul]
    rw [hC]
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  have hPower := hLimit.norm.pow 2
  simp only [hOne,one_pow] at hPower
  have hInv : Tendsto (fun R : ℝ ↦ R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hDifference := hPower.sub (hInv.pow 2)
  simp only [zero_pow (by decide : (2:ℕ)≠0),sub_zero] at hDifference
  have hRadius : Tendsto (fun R : ℝ ↦ (∫ x,K R x*(K R x-1) ∂μ)/R^4) atTop (𝓝 1) := by
    refine hDifference.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    have hInt : Integrable (K R) μ :=
      memLp_one_iff_integrable.mp ((hK R).mono_exponent (by norm_num))
    have hSq : Integrable (fun x ↦ K R x^2) μ := (hK R).integrable_sq
    change ‖C R‖^2-R⁻¹^2=(∫ x,K R x*(K R x-1) ∂μ)/R^4
    simp_rw [mul_sub,mul_one,← pow_two]
    rw [hSecond,integral_sub hSq hInt,hMean R hR]
    field_simp [hR.ne']
  refine (hRadius.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simp only [Function.comp_apply,show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hs]


theorem tendsto_crossover_diskVariance_of_L2
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (K : ℝ→Ω→ℝ) (hK : ∀ R,MemLp (K R) 2 μ)
    (hLimit : Tendsto (fun R : ℝ ↦ (R^2)⁻¹ • (hK R).toLp (K R)) atTop
      (𝓝 (Lp.const 2 μ (1:ℝ)))) :
    Tendsto (fun s : ℝ ↦ ∫ x,(K (Real.sqrt s) x/s-1)^2 ∂μ) atTop (𝓝 0) := by
  let C (R : ℝ) := (R^2)⁻¹ • (hK R).toLp (K R)
  let e := Lp.const 2 μ (1:ℝ)
  change Tendsto C atTop (𝓝 e) at hLimit
  have hN (R : ℝ) : ‖C R-e‖^2=∫ x,(K R x/R^2-1)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,pow_two]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (C R) e,Lp.coeFn_const (c:=(1:ℝ)) (p:=2) (μ:=μ),
      Lp.coeFn_smul ((R^2)⁻¹) ((hK R).toLp (K R)),(hK R).coeFn_toLp] with x h₁ h₂ h₃ h₄
    have hC : C R x=(R^2)⁻¹*K R x := by
      change ((R^2)⁻¹ • (hK R).toLp (K R)) x=_
      rw [h₃,Pi.smul_apply,h₄,smul_eq_mul]
    rw [h₁,Pi.sub_apply,show e x=1 from h₂,hC]
    simp only [div_eq_inv_mul,pow_two]
  have hConst : Tendsto (fun _ : ℝ ↦ e) atTop (𝓝 e) := tendsto_const_nhds
  have h : Tendsto (fun R : ℝ ↦ ‖C R-e‖^2) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using (hLimit.sub hConst).norm.pow 2
  have hRad := h.congr hN
  refine (hRad.comp Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
  simp only [Function.comp_apply,Real.sq_sqrt hs]

end NHBandPoisson
