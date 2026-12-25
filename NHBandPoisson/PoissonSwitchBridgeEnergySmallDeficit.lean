module

public import NHBandPoisson.ConditionalLowerTailDeficitLaw
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTail
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailFirstCorrection

/-! The deficit below a small bridge-energy cutoff has an
exponential limit and a signed first correction. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBridgeEnergyRawLaw_smallDeficit_limit :
    let β := poissonSwitchVarianceRate/8
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    let P := lowerTailDeficitLaw poissonSwitchBridgeEnergyRawLaw
    Tendsto P (𝓝[>] (0:ℝ)) (𝓝 (exponentialLowerTailDeficitLimitLaw β hβ)) ∧
      ∀ t ≥ 0, Tendsto (fun x : ℝ ↦ ((P x : Measure ℝ).real (Ioi t)-Real.exp (-β*t))/x)
        (𝓝[>] (0:ℝ)) (𝓝 (-(β*t^2)*Real.exp (-β*t))) := by
  intro β hβ P
  apply tendsto_lowerTailDeficitLaw_exponential poissonSwitchBridgeEnergyRawLaw
    measure_poissonSwitchBrownianBridgeEnergy_singleton
    (fun _ hx ↦ measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_pos hx) hβ
    (by positivity : 0 < 2*Real.sqrt 2/Real.sqrt Real.pi)
  · simpa only [β,div_div] using tendsto_exp_mul_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic
  · exact tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_firstCorrection

theorem poissonCountNormalizedSwitchBridgeEnergyLimitLaw_smallDeficit_limit :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let hβ : 0 < β := by positivity [poissonSwitchVarianceRate_pos]
    let P := lowerTailDeficitLaw poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    Tendsto P (𝓝[>] (0:ℝ)) (𝓝 (exponentialLowerTailDeficitLimitLaw β hβ)) ∧
      ∀ t ≥ 0, Tendsto (fun x : ℝ ↦ ((P x : Measure ℝ).real (Ioi t)-Real.exp (-β*t))/x)
        (𝓝[>] (0:ℝ)) (𝓝 (-(β*t^2)*Real.exp (-β*t))) := by
  intro β hβ P
  apply tendsto_lowerTailDeficitLaw_exponential poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton
    (fun _ hx ↦ measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_pos hx) hβ
    (by positivity : 0 < 2*Real.sqrt 2/Real.sqrt Real.pi)
  · simpa only [β,div_div] using tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic
  · exact tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_firstCorrection

end NHBandPoisson.PlanarPoissonSample
