module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailDensitySeries
public import NHBandPoisson.PoissonSwitchBridgeEnergyScaledSmallTailSeriesSlopeLimit
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailFirstCorrection

/-! The bridge energy density shares the small-energy exponential
with its distribution function, with a different polynomial prefactor. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_poissonSwitchBridgeEnergyRawDensity_smallTail_firstCorrection :
    let β := poissonSwitchVarianceRate/8
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    let f := realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0
    Tendsto (fun x : ℝ ↦ (x^2*Real.exp (β/x)*f x-β*C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (-(3/16)*C)) := by
  intro β C f
  let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
  let F (x : ℝ) := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)
  let D := poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope
  have hβ : 0 < β := by unfold β; positivity [poissonSwitchVarianceRate_pos]
  have hP := tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_firstCorrection.const_mul β
  change Tendsto (fun x : ℝ ↦ β*((Real.exp (β/x)*F x-C)/x))
    (𝓝[>] 0) (𝓝 (β*(-(3/(16*β))*C))) at hP
  rw [show β*(-(3/(16*β))*C) = -(3/16)*C by field_simp [hβ.ne']] at hP
  have hD := tendsto_mul_poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope.const_mul K
  rw [mul_zero] at hD
  have h := hP.add hD
  rw [add_zero] at h
  refine h.congr' ?_
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  filter_upwards [hPos] with x hx
  have he := realDensityDerivativeValue_poissonSwitchBridgeEnergyRawLaw_smallTailSeries hx
  dsimp only at he
  rw [poissonSwitchBridgeEnergySmallTailSeriesParameter_zero_sq] at he
  change β*((Real.exp (β/x)*F x-C)/x)+K*(x*D x) = (x^2*Real.exp (β/x)*f x-β*C)/x
  change x^2*Real.exp (β/x)*f x = β*Real.exp (β/x)*F x+K*x^2*D x at he
  rw [he]
  field_simp [hx.ne']
  ring

def poissonCountNormalizedSwitchBridgeEnergyDensity (x : ℝ) : ℝ :=
  deriv (fun y : ℝ ↦ (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic y)) x

theorem poissonCountNormalizedSwitchBridgeEnergyDensity_eq_rescaled_raw (x : ℝ) :
    let scale := 4/Real.pi
    poissonCountNormalizedSwitchBridgeEnergyDensity x =
      scale*realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0 (scale*x) := by
  intro scale
  let F (x : ℝ) := (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)
  let G (x : ℝ) := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)
  let f := realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0
  have he : G = fun y : ℝ ↦ F (scale*y) := by
    funext y
    unfold F G
    rw [measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_eq_raw,div_inv_eq_mul,mul_comm y]
  have hd : HasDerivAt (fun y : ℝ ↦ scale*y) scale x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul scale
  have h := (hasDerivAt_poissonSwitchBridgeEnergyRawCDF_density (scale*x)).comp x hd
  change deriv G x = scale*f (scale*x)
  rw [he,show deriv (fun y : ℝ ↦ F (scale*y)) x = f (scale*x)*scale from h.deriv,mul_comm]

theorem tendsto_poissonCountNormalizedSwitchBridgeEnergyDensity_smallTail_firstCorrection :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (fun x : ℝ ↦ (x^2*Real.exp (β/x)*poissonCountNormalizedSwitchBridgeEnergyDensity x-β*C)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (-(3/16)*C)) := by
  intro β C
  let scale := 4/Real.pi
  let β₀ := poissonSwitchVarianceRate/8
  let f := realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0
  have hs : 0 < scale := by unfold scale; positivity
  have hβ : β₀/scale = β := by unfold β β₀ scale; rw [div_div]
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hAt : Tendsto (fun x : ℝ ↦ scale*x) (𝓝[>] 0) (𝓝[>] 0) := by
    have h := (continuous_id.const_mul scale).continuousAt (x:=(0:ℝ)).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [id_eq,mul_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
      (hPos.mono fun _ hx ↦ mul_pos hs hx)
  have h := tendsto_poissonSwitchBridgeEnergyRawDensity_smallTail_firstCorrection.comp hAt
  refine h.congr' ?_
  filter_upwards [hPos] with x hx
  have he : β₀/(scale*x) = β/x := by rw [← hβ]; exact (div_div β₀ scale x).symm
  change ((scale*x)^2*Real.exp (β₀/(scale*x))*f (scale*x)-β₀*C)/(scale*x) = _
  rw [he,poissonCountNormalizedSwitchBridgeEnergyDensity_eq_rescaled_raw,← hβ]
  change ((scale*x)^2*Real.exp ((β₀/scale)/x)*f (scale*x)-β₀*C)/(scale*x) =
    (x^2*Real.exp ((β₀/scale)/x)*(scale*f (scale*x))-(β₀/scale)*C)/x
  field_simp [hs.ne',hx.ne']


private theorem tendsto_of_smallTail_firstCorrection {H : ℝ → ℝ} {A B : ℝ}
    (h : Tendsto (fun x : ℝ ↦ (H x-A)/x) (𝓝[>] (0:ℝ)) (𝓝 B)) :
    Tendsto H (𝓝[>] (0:ℝ)) (𝓝 A) := by
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := (h.mul hx).const_add A
  rw [mul_zero,add_zero] at hh
  refine hh.congr' ?_
  have hPos : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  filter_upwards [hPos] with x hx
  rw [div_mul_cancel₀ _ hx.ne']
  ring

theorem tendsto_poissonSwitchBridgeEnergyRawDensity_smallTail_prefactor :
    let β := poissonSwitchVarianceRate/8
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    let f := realDensityDerivativeValue (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 0
    Tendsto (fun x : ℝ ↦ x^2*Real.exp (β/x)*f x) (𝓝[>] (0:ℝ)) (𝓝 (β*C)) :=
  tendsto_of_smallTail_firstCorrection tendsto_poissonSwitchBridgeEnergyRawDensity_smallTail_firstCorrection

theorem tendsto_poissonCountNormalizedSwitchBridgeEnergyDensity_smallTail_prefactor :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (fun x : ℝ ↦ x^2*Real.exp (β/x)*poissonCountNormalizedSwitchBridgeEnergyDensity x)
      (𝓝[>] (0:ℝ)) (𝓝 (β*C)) :=
  tendsto_of_smallTail_firstCorrection tendsto_poissonCountNormalizedSwitchBridgeEnergyDensity_smallTail_firstCorrection

end NHBandPoisson.PlanarPoissonSample
