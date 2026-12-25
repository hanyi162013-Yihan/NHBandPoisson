module

public import NHBandPoisson.PoissonSwitchProfileEnergyTailBound
public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeEnergyMean
public import NHBandPoisson.NonnegativeObservationMeanConvergence

/-! The actual observed-count Poisson energy converges in mean
to the scaled Brownian bridge mean after taking expectations. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_integral_poissonCountNormalizedSwitchProfileEnergy :
    Tendsto (fun n ↦ ∫ p, poissonCountNormalizedSwitchProfileEnergy n p ∂law) atTop
      (𝓝 (poissonSwitchVarianceRate/(6*(4/Real.pi)))) := by
  obtain ⟨K,_,hB⟩ := exists_measureReal_poissonCountNormalizedSwitchProfileEnergy_gt_le
  obtain ⟨hI,hM⟩ := integrable_id_and_integral_poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hQ : ∀ᵐ x ∂(poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ), 0 ≤ x := by
    let μ := (poissonCountNormalizedSwitchBridgePathLimitLaw : Measure C(unitInterval, ℝ))
    have hm := continuous_unitIntervalPathEnergy.measurable
    change ∀ᵐ x ∂μ.map unitIntervalPathEnergy, 0 ≤ x
    refine (ae_map_iff hm.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr ?_
    exact ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have h := tendsto_integral_of_tendsto_nonnegative_observationLaw_of_invSquare law
    measurable_poissonCountNormalizedSwitchProfileEnergy
    (fun n ↦ ae_of_all _ (poissonCountNormalizedSwitchProfileEnergy_nonneg n))
    hB hQ hI tendsto_poissonCountNormalizedSwitchProfileEnergyLaw
  rwa [hM] at h

end NHBandPoisson.PlanarPoissonSample
