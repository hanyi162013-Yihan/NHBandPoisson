module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureComparison
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaExactTail
public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureLaplaceLimit

/-! Inverting the factored Laplace transform identifies the signed
threshold error exactly as one derivative of the comparison density. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBridgeEnergyRawLaw_laplace_sub_gammaQuadratureRawLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    let Q := poissonSwitchBridgeEnergyRawLawWithRemainder N (poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd)
    let U := poissonSwitchBridgeEnergyRawLawWithRemainder N
      (poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd)
    (∫ x, Real.exp (-u*x) ∂(poissonSwitchBridgeEnergyRawLaw : Measure ℝ))-(∫ x, Real.exp (-u*x) ∂(Q : Measure ℝ)) =
      poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
        poissonSwitchBridgeEnergyGammaQuadratureDefect N hd*u^(2*d+2)*
        (∫ x, Real.exp (-u*x) ∂(U : Measure ℝ)) := by
  intro Q U
  unfold Q U
  rw [integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLaw hu,
    integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLawWithRemainder,
    integral_exp_neg_mul_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd hu,
    integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLawWithRemainder]
  exact gammaQuadratureLaplace_bias_eq_comparisonRemainderLaplace N hd hu

set_option maxHeartbeats 3500000 in
theorem measureReal_poissonCountNormalizedSwitchBridgeEnergy_sub_gammaQuadratureLaw
    (N : ℕ) {d : ℕ} (hd : 0 < d)
    (D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) (2*d+1))
    (DN : RealDensityDerivativeChain (poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ) (2*d+1))
    (x : ℝ) :
    (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x)-
      (poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd : Measure ℝ).real (Ioi x) =
        -(poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
          poissonSwitchBridgeEnergyGammaQuadratureDefect N hd)*
          (DN.add_independentProbabilityLaw (poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd)).value
            (2*d+1) (x/(4/Real.pi)⁻¹) := by
  let A := poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd
  let C := poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd
  let DQ := DN.add_independentProbabilityLaw A
  let DU := DN.add_independentProbabilityLaw C
  obtain ⟨hP,hQ⟩ := measureReal_normalized_tail_pair_eq_raw_with_remainder N A x
  unfold poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw
  rw [hP,hQ]
  exact D.measureReal_Ioi_sub_eq_neg_mul_value_of_laplace_factorization DQ DU ae_poissonSwitchBridgeEnergyRawLaw_nonneg
    (ae_poissonSwitchBridgeEnergyRawLawWithRemainder_nonneg N A
      (ae_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw_nonneg N hd))
    (ae_poissonSwitchBridgeEnergyRawLawWithRemainder_nonneg N C
      (ae_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_nonneg N hd))
    integrable_id_poissonSwitchBridgeEnergyRawLaw (integrable_id_poissonSwitchBridgeEnergyRawLawWithRemainder N A
      (integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureRemainderLaw N hd).1) le_rfl
    (fun _ hu ↦ poissonSwitchBridgeEnergyRawLaw_laplace_sub_gammaQuadratureRawLaw N hd hu.le) _

end NHBandPoisson.PlanarPoissonSample
