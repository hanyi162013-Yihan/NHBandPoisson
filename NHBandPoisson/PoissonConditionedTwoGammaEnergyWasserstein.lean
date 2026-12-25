module

public import NHBandPoisson.PoissonConditionedEnergyWasserstein
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaSharp

/-! The finite Poisson energy under endpoint conditioning has the
same eleventh-power Wasserstein limit without clipping. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem exists_poissonSwitchEnergyGivenEndpoint_twoGammaWassersteinOne_limit :
    let c := (4/Real.pi)⁻¹
    let b := 1024*(poissonSwitchVarianceRate/Real.pi^2)^6/130977
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 5,
        let K := c*b*(∫ t, |D.value 5 t|)
        0 < K ∧ PoissonSwitchEnergyGivenEndpointWassersteinLimit N 11
          poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw K := by
  intro c b
  obtain ⟨N,hMono,hN,hRate⟩ := exists_poissonSwitchEnergyGivenEndpoint_wassersteinOne_limits_on_diagonal 11
  obtain ⟨D,_,hK,_,hW,_⟩ := exists_twoGamma_energy_distance_limits
  obtain ⟨_,hI,_,_⟩ := exists_eleventh_power_twoGamma_tail_profiles
  exact ⟨N,hMono,hN,D,hK,hRate 11 le_rfl _
    (c*b*(∫ t, |D.value 5 t|)) (Eventually.of_forall hI) hW⟩

end NHBandPoisson.PlanarPoissonSample
