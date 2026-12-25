module

public import NHBandPoisson.PoissonSwitchBridgeEnergySmallDeficit
public import NHBandPoisson.ConditionalLowerTailDeficitMoments

/-! The mean, higher moments, and Wasserstein distance of the
small bridge-energy deficit have explicit first corrections. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBridgeEnergyRawLaw_smallDeficit_moment_and_wassersteinCorrections :
    let β := poissonSwitchVarianceRate/8
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    let P := lowerTailDeficitLaw poissonSwitchBridgeEnergyRawLaw
    let Q := exponentialLowerTailDeficitLimitLaw β hβ
    (∀ k : ℕ, Tendsto (fun x : ℝ ↦ ((∫ y : ℝ, y^(k+1) ∂(P x : Measure ℝ))-
      Real.Gamma ((k:ℝ)+2)/β^(k+1))/x) (𝓝[>] (0:ℝ))
      (𝓝 (-(((k:ℝ)+1)*Real.Gamma ((k:ℝ)+3)/β^(k+2))))) ∧
    Tendsto (fun x : ℝ ↦ (realWassersteinOne (P x) Q).toReal/x)
      (𝓝[>] (0:ℝ)) (𝓝 (2/β^2)) := by
  intro β hβ P Q
  apply lowerTailDeficitLaw_moment_and_wassersteinCorrections poissonSwitchBridgeEnergyRawLaw
    ae_poissonSwitchBridgeEnergyRawLaw_nonneg measure_poissonSwitchBrownianBridgeEnergy_singleton
    (fun _ hx ↦ measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_pos hx)
    hβ (by positivity : 0 < 2*Real.sqrt 2/Real.sqrt Real.pi)
  · simpa only [β,div_div] using tendsto_exp_mul_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic
  · exact tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_firstCorrection

theorem poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_moment_and_wassersteinCorrections :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    let P := lowerTailDeficitLaw poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    let Q := exponentialLowerTailDeficitLimitLaw β hβ
    (∀ k : ℕ, Tendsto (fun x : ℝ ↦ ((∫ y : ℝ, y^(k+1) ∂(P x : Measure ℝ))-
      Real.Gamma ((k:ℝ)+2)/β^(k+1))/x) (𝓝[>] (0:ℝ))
      (𝓝 (-(((k:ℝ)+1)*Real.Gamma ((k:ℝ)+3)/β^(k+2))))) ∧
    Tendsto (fun x : ℝ ↦ (realWassersteinOne (P x) Q).toReal/x)
      (𝓝[>] (0:ℝ)) (𝓝 (2/β^2)) := by
  intro β hβ P Q
  apply lowerTailDeficitLaw_moment_and_wassersteinCorrections poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton
    (fun _ hx ↦ measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_pos hx)
    hβ (by positivity : 0 < 2*Real.sqrt 2/Real.sqrt Real.pi)
  · simpa only [β,div_div] using tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic
  · exact tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_firstCorrection

end NHBandPoisson.PlanarPoissonSample
