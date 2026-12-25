module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureExactTail
public import NHBandPoisson.RealDensityValueDifferenceLaplace

/-! The signed density difference and all its derivatives are exact
multiples of higher derivatives of the comparison density. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem value_poissonSwitchBridgeEnergyRawLaw_sub_gammaQuadratureRawLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) {m j : ℕ} (hj : j+(2*d+2) ≤ m)
    (D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) m)
    (DN : RealDensityDerivativeChain (poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ) m)
    (x : ℝ) :
    D.value j x-(DN.add_independentProbabilityLaw (poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd)).value j x =
      poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*poissonSwitchBridgeEnergyGammaQuadratureDefect N hd*
        (DN.add_independentProbabilityLaw (poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd)).value
          (j+(2*d+2)) x := by
  let A := poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd
  let C := poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd
  let DQ := DN.add_independentProbabilityLaw A
  let DU := DN.add_independentProbabilityLaw C
  have hj' : j ≤ m := (Nat.le_add_right j (2*d+2)).trans hj
  exact D.value_sub_eq_mul_value_of_laplace_factorization DQ DU ae_poissonSwitchBridgeEnergyRawLaw_nonneg
    (ae_poissonSwitchBridgeEnergyRawLawWithRemainder_nonneg N A
      (ae_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw_nonneg N hd))
    (ae_poissonSwitchBridgeEnergyRawLawWithRemainder_nonneg N C
      (ae_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_nonneg N hd))
    hj' hj' hj (fun _ hu ↦ poissonSwitchBridgeEnergyRawLaw_laplace_sub_gammaQuadratureRawLaw N hd hu.le) x

end NHBandPoisson.PlanarPoissonSample
