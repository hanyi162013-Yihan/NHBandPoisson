module

public import NHBandPoisson.ReciprocalEnergyExtremeProcess
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallQuantile

/-! The reciprocal extreme coordinates of independent bridge energies
converge to the common Poisson process for both normalizations. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_poissonSwitchBridgeEnergyRawLaw_extremeProcess :
    let β := poissonSwitchVarianceRate/8
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (centeredReciprocalEnergyCoordinateProcessLaw poissonSwitchBridgeEnergyRawLaw β C)
      atTop (𝓝 extremeCoordinatePoissonLaw) := by
  intro β C
  exact tendsto_centeredReciprocalEnergyCoordinateProcessLaw
    (by unfold β; positivity [poissonSwitchVarianceRate_pos]) (by unfold C; positivity)
    (cdf_zero_of_ae_nonneg_of_no_atom_at_zero ae_poissonSwitchBridgeEnergyRawLaw_nonneg
      (measure_poissonSwitchBrownianBridgeEnergy_singleton 0))
    poissonSwitchBridgeEnergyRawLaw_small_quantile_asymptotics.1

theorem tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_extremeProcess :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (centeredReciprocalEnergyCoordinateProcessLaw poissonCountNormalizedSwitchBridgeEnergyLimitLaw β C)
      atTop (𝓝 extremeCoordinatePoissonLaw) := by
  intro β C
  exact tendsto_centeredReciprocalEnergyCoordinateProcessLaw
    (by unfold β; positivity [poissonSwitchVarianceRate_pos]) (by unfold C; positivity)
    (cdf_zero_of_ae_nonneg_of_no_atom_at_zero ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
      (measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton 0))
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_small_quantile_asymptotics.1

end NHBandPoisson.PlanarPoissonSample
