module

public import NHBandPoisson.PoissonSwitchBridgeEnergyLaplaceAtInfinity
public import NHBandPoisson.LaplaceSquareRootSmallEnergyLimit
public import NHBandPoisson.SwitchProfileEnergyLaplaceLimit

/-! The integrated squared bridge has an exact logarithmic lower tail
with the rescaling used by the count-normalized limit law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_log_poissonSwitchBridgeEnergyRawLaw_laplace_sq_div_atTop :
    Tendsto (fun s : ℝ ↦ Real.log (realProbabilityLaplace poissonSwitchBridgeEnergyRawLaw (s^2))/s)
      atTop (𝓝 (-(Real.sqrt (2*poissonSwitchVarianceRate)/2))) := by
  simp_rw [realProbabilityLaplace,integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLaw (sq_nonneg _)]
  simpa only [neg_div] using tendsto_log_poissonSwitchBridgeEnergyLaplace_sq_div_atTop

theorem measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_pos {x : ℝ} (hx : 0 < x) :
    0 < (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x) :=
  measureReal_Iic_pos_of_log_probabilityLaplace_sq_div_atTop ae_poissonSwitchBridgeEnergyRawLaw_nonneg
    (by positivity [poissonSwitchVarianceRate_pos])
    tendsto_log_poissonSwitchBridgeEnergyRawLaw_laplace_sq_div_atTop hx

theorem tendsto_mul_log_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic :
    Tendsto (fun x : ℝ ↦ x*Real.log ((poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Iic x)))
      (𝓝[>] 0) (𝓝 (-poissonSwitchVarianceRate/8)) := by
  have h := tendsto_mul_log_measureReal_Iic_of_log_probabilityLaplace_sq_div_atTop
    ae_poissonSwitchBridgeEnergyRawLaw_nonneg (by positivity [poissonSwitchVarianceRate_pos])
    tendsto_log_poissonSwitchBridgeEnergyRawLaw_laplace_sq_div_atTop
  have he : -((Real.sqrt (2*poissonSwitchVarianceRate)/2)^2)/4 = -poissonSwitchVarianceRate/8 := by
    rw [div_pow,Real.sq_sqrt (by positivity [poissonSwitchVarianceRate_pos])]
    ring
  rwa [he] at h

theorem tendsto_log_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_laplace_sq_div_atTop :
    let k := Real.sqrt (2*poissonSwitchVarianceRate)/2
    let c := (Real.sqrt (4/Real.pi))⁻¹
    Tendsto (fun s : ℝ ↦ Real.log (realProbabilityLaplace poissonCountNormalizedSwitchBridgeEnergyLimitLaw (s^2))/s)
      atTop (𝓝 (-(k*c))) := by
  intro k c
  have hc : 0 < c := by unfold c; positivity
  have h := tendsto_log_probabilityLaplace_sq_rescaled_div_atTop
    tendsto_log_poissonSwitchBridgeEnergyRawLaw_laplace_sq_div_atTop hc
  rw [neg_mul] at h
  refine h.congr fun s ↦ ?_
  have he : (c*s)^2 = s^2/(4/Real.pi) := by
    unfold c
    rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity)]
    rw [div_eq_inv_mul (s^2) (4/Real.pi)]
  change Real.log (realProbabilityLaplace poissonSwitchBridgeEnergyRawLaw ((c*s)^2))/s = _
  rw [realProbabilityLaplace,integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLaw (sq_nonneg (c*s)),he]
  rw [realProbabilityLaplace,integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw (sq_nonneg s)]

theorem measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_pos {x : ℝ} (hx : 0 < x) :
    0 < (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x) :=
  measureReal_Iic_pos_of_log_probabilityLaplace_sq_div_atTop ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
    (by positivity [poissonSwitchVarianceRate_pos])
    tendsto_log_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_laplace_sq_div_atTop hx

theorem tendsto_mul_log_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic :
    Tendsto (fun x : ℝ ↦ x*Real.log ((poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Iic x)))
      (𝓝[>] 0) (𝓝 (-poissonSwitchVarianceRate/(8*(4/Real.pi)))) := by
  have h := tendsto_mul_log_measureReal_Iic_of_log_probabilityLaplace_sq_div_atTop
    ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg (by positivity [poissonSwitchVarianceRate_pos])
    tendsto_log_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_laplace_sq_div_atTop
  have he : -((Real.sqrt (2*poissonSwitchVarianceRate)/2*(Real.sqrt (4/Real.pi))⁻¹)^2)/4 =
      -poissonSwitchVarianceRate/(8*(4/Real.pi)) := by
    rw [mul_pow,div_pow,inv_pow,Real.sq_sqrt (by positivity [poissonSwitchVarianceRate_pos]),
      Real.sq_sqrt (by positivity)]
    ring
  rwa [he] at h

end NHBandPoisson.PlanarPoissonSample
