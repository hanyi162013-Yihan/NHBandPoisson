module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailPrefactor
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailSeriesRemainder

/-! The small-energy probability has an explicit first-order
correction after removing its leading exponential. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_poissonSwitchBridgeEnergySmallTailSeries_firstCorrection :
    let β := (poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2
    let c := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal-c)/x)
      (𝓝[>] 0) (𝓝 (-(3/(16*β))*c)) := by
  intro β c
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter 0
  let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
  let F (x : ℝ) := Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal
  let G := reciprocalGaussianGammaFactor b
  let R (x : ℝ) := F x-K*G x
  have hb : 0 < b := poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0
  have hβ : 0 < β := sq_pos_of_pos hb
  obtain ⟨M,_,hM⟩ := exists_smallTailSeries_remainder_exponential_bound
  have hX : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), x ∈ Ioc (0:ℝ) 1 := by
    filter_upwards [show ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin,
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds] with x hx h1
    exact ⟨hx,h1.le⟩
  have hFast : Tendsto (fun x : ℝ ↦ M*Real.exp (-4*β/x)/x) (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (4*β) (by positivity)).comp
      (tendsto_inv_nhdsGT_zero : Tendsto (fun x : ℝ ↦ x⁻¹) (𝓝[>] 0) atTop)).const_mul M
    rw [mul_zero] at h
    refine h.congr fun x ↦ ?_
    change M*((x⁻¹)^(1:ℝ)*Real.exp (-(4*β)*x⁻¹)) = _
    rw [Real.rpow_one,show -(4*β)*x⁻¹ = -4*β/x by rw [div_eq_mul_inv]; ring]
    ring
  have hR : Tendsto (fun x : ℝ ↦ R x/x) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hFast ?_ ?_
    · filter_upwards [hX] with x hx
      exact div_nonneg (hM x hx).1 hx.1.le
    · filter_upwards [hX] with x hx
      exact div_le_div_of_nonneg_right (hM x hx).2 hx.1.le
  have hC : K*(1/(Real.sqrt Real.pi*Real.sqrt b)) = c := poissonSwitchBridgeEnergySeriesPrefactor
  have hZero : K*G 0 = c := by unfold G; rw [reciprocalGaussianGammaFactor_zero hb,hC]
  have hSlope := (tendsto_reciprocalGaussianGammaFactor_slope_nhdsGT_zero hb).const_mul K
  have hCE : K*(-(3/(16*b^2))*(1/(Real.sqrt Real.pi*Real.sqrt b))) = -(3/(16*β))*c := by
    change K*(-(3/(16*β))*(1/(Real.sqrt Real.pi*Real.sqrt b))) = _
    rw [← hC]
    ring
  rw [hCE] at hSlope
  have hSum := hR.add hSlope
  rw [zero_add] at hSum
  refine hSum.congr fun x ↦ ?_
  change R x/x+K*((G x-G 0)/x) = (F x-c)/x
  rw [← hZero]
  unfold R
  ring

theorem tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_firstCorrection :
    let β := poissonSwitchVarianceRate/8
    let c := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (fun x : ℝ ↦
      (Real.exp (β/x)*(poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)-c)/x)
      (𝓝[>] 0) (𝓝 (-(3/(16*β))*c)) := by
  intro β c
  let f (x : ℝ) := (Real.exp (β/x)*(poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)-c)/x
  let g (x : ℝ) := (Real.exp (β/x)*(poissonSwitchBridgeEnergySmallTailSeries x).toReal-c)/x
  have hP := continuous_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic
  have hD : ContinuousOn (fun x : ℝ ↦ β/x) (Ioi 0) :=
    continuousOn_const.div continuous_id.continuousOn fun x hx ↦ (show 0 < x from hx).ne'
  have hf : ContinuousOn f (Ioi 0) :=
    (((Real.continuous_exp.comp_continuousOn hD).mul hP.continuousOn).sub continuousOn_const).div
      continuous_id.continuousOn (fun x hx ↦ (show 0 < x from hx).ne')
  have he : f =ᵐ[volume] g := ae_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_eq_smallTailSeries.mono
    fun x hx ↦ congrArg (fun y : ℝ ↦ (Real.exp (β/x)*y-c)/x) hx
  have h := tendsto_poissonSwitchBridgeEnergySmallTailSeries_firstCorrection
  change Tendsto (fun x : ℝ ↦
    (Real.exp ((poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2/x)*
      (poissonSwitchBridgeEnergySmallTailSeries x).toReal-c)/x)
    (𝓝[>] 0) (𝓝 (-(3/(16*(poissonSwitchBridgeEnergySmallTailSeriesParameter 0)^2))*c)) at h
  rw [poissonSwitchBridgeEnergySmallTailSeriesParameter_zero_sq] at h
  exact tendsto_nhdsGT_of_ae_eq_of_continuousOn hf he h

theorem tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_firstCorrection :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let c := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (fun x : ℝ ↦
      (Real.exp (β/x)*(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)-c)/x)
      (𝓝[>] 0) (𝓝 (-(3/(16*β))*c)) := by
  intro β c
  let scale := 4/Real.pi
  let β₀ := poissonSwitchVarianceRate/8
  have hscale : 0 < scale := by unfold scale; positivity
  have hβ₀ : 0 < β₀ := by unfold β₀; positivity [poissonSwitchVarianceRate_pos]
  have hAt : Tendsto (fun x : ℝ ↦ scale*x) (𝓝[>] 0) (𝓝[>] 0) := by
    have h := (continuous_id.const_mul scale).continuousAt (x:=(0:ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [id_eq,mul_zero] at h
    have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h (hPos.mono fun _ hx ↦ mul_pos hscale hx)
  have h := (tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_firstCorrection.comp hAt).const_mul scale
  have hβ : β₀/scale = β := by unfold β β₀ scale; rw [div_div]
  have hC : scale*(-(3/(16*β₀))*c) = -(3/(16*β))*c := by
    rw [← hβ]
    field_simp [hscale.ne',hβ₀.ne']
  change Tendsto (fun x : ℝ ↦ scale*((Real.exp (β₀/(scale*x))*
    (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic (scale*x))-c)/(scale*x)))
    (𝓝[>] 0) (𝓝 (scale*(-(3/(16*β₀))*c))) at h
  rw [hC] at h
  refine h.congr' ?_
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [hPos] with x hx
  rw [measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_eq_raw,
    show x/(4/Real.pi)⁻¹ = scale*x by unfold scale; rw [div_inv_eq_mul,mul_comm],
    show β₀/(scale*x) = β/x by rw [← hβ]; exact (div_div β₀ scale x).symm]
  field_simp [hx.ne',hscale.ne']

end NHBandPoisson.PlanarPoissonSample
