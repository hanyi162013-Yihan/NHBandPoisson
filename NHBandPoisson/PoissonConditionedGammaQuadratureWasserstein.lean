module

public import NHBandPoisson.PoissonConditionedEnergyWasserstein
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyGammaQuadratureSharp

/-! One slow mode schedule gives the full Wasserstein-1 limit
at every fixed gamma order for finite conditioned Poisson observations. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem exists_poissonSwitchEnergyGivenEndpoint_all_gammaQuadratureWassersteinOne_limits :
    let c := (4/Real.pi)⁻¹
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ (d : ℕ) (hd : 0 < d),
        ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) (2*d+1),
          let b := poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
            poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d
          let K := c*b*(∫ t, |D.value (2*d+1) t|)
          0 < K ∧ PoissonSwitchEnergyGivenEndpointWassersteinLimit N (4*d+3)
            (fun j ↦ poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw j hd) K := by
  intro c
  obtain ⟨N,hMono,hN,hRate⟩ := exists_poissonSwitchEnergyGivenEndpoint_all_wassersteinOne_limits_on_diagonal
  refine ⟨N,hMono,hN,?_⟩
  intro d hd
  obtain ⟨D,_,hK,_,hW,_⟩ := exists_gammaQuadrature_energy_distance_limits hd
  obtain ⟨_,hI,_,_⟩ := exists_scaled_gammaQuadrature_tail_profiles hd
  exact ⟨D,hK,hRate (4*d+3) _ _ (Eventually.of_forall hI) hW⟩

end NHBandPoisson.PlanarPoissonSample
