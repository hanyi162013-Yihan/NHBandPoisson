module

public import NHBandPoisson.PoissonSwitchBridgeEnergyRawLaws
public import NHBandPoisson.PoissonSwitchBridgeEnergyDerivativeChainLimit
public import NHBandPoisson.RealDensityIndependentSum
public import NHBandPoisson.RealDensitySignedTailLaplace

/-! The exact raw tail difference is a fifth derivative of the
retained-mode law convolved with the positive comparison remainder. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 3300000 in
theorem measureReal_poissonSwitchBridgeEnergyRawLaw_sub_twoGammaRawLaw
    (N : ℕ)
    (D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 5)
    (DN : RealDensityDerivativeChain (poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ) 5)
    (t : ℝ) :
    (poissonSwitchBridgeEnergyRawLaw : Measure ℝ).real (Ioi t)-
      (poissonSwitchBridgeEnergyTwoGammaRawLaw N : Measure ℝ).real (Ioi t) =
        -((32/6 : ℝ)*poissonSwitchBridgeEnergyQuadratureSixthDefect N)*
          (DN.add_independentProbabilityLaw (poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw N)).value 5 t := by
  let DQ := DN.add_independentProbabilityLaw (poissonSwitchBridgeEnergyTwoGammaRemainderLaw N)
  let DR := DN.add_independentProbabilityLaw (poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw N)
  exact D.measureReal_Ioi_sub_eq_neg_mul_value_of_laplace_factorization DQ DR
    ae_poissonSwitchBridgeEnergyRawLaw_nonneg (ae_poissonSwitchBridgeEnergyTwoGammaRawLaw_nonneg N)
    (ae_poissonSwitchBridgeEnergyTwoGammaComparisonRawLaw_nonneg N)
    integrable_id_poissonSwitchBridgeEnergyRawLaw (integrable_id_poissonSwitchBridgeEnergyTwoGammaRawLaw N)
    (Nat.le_refl 5) (fun _ hu ↦ poissonSwitchBridgeEnergyRawLaw_laplace_sub_twoGammaRawLaw N hu.le) t

end NHBandPoisson.PlanarPoissonSample
