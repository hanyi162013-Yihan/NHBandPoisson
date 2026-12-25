module

public import NHBandPoisson.PoissonSwitchBridgeEnergyTwoGammaComparison

/-! Raw bridge energy laws and their transforms, before the
deterministic count normalization. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson.PlanarPoissonSample

local notation "μ" => (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))

def poissonSwitchBridgeEnergyRawLaw : ProbabilityMeasure ℝ :=
  poissonSwitchBrownianBridgePathLaw.map unitIntervalPathEnergy

def poissonSwitchBridgeEnergyPartialRawLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  poissonSwitchBrownianBridgePathLaw.map (poissonSwitchBridgeEnergyPartialSum N)

def poissonSwitchBridgeEnergyRawLawWithRemainder (N : ℕ) (R : ProbabilityMeasure ℝ) :
    ProbabilityMeasure ℝ :=
  independentRealSumWithShiftLaw 0 (poissonSwitchBridgeEnergyPartialRawLaw N) R

def poissonSwitchBridgeEnergyTwoGammaRawLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  poissonSwitchBridgeEnergyRawLawWithRemainder N (poissonSwitchBridgeEnergyTwoGammaRemainderLaw N)

def poissonSwitchBridgeEnergyTwoGammaComparisonRawLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  poissonSwitchBridgeEnergyRawLawWithRemainder N (poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw N)

theorem ae_poissonSwitchBridgeEnergyRawLaw_nonneg :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyRawLaw : Measure ℝ), 0 ≤ x := by
  change ∀ᵐ x ∂(μ).map unitIntervalPathEnergy, 0 ≤ x
  exact (ae_map_iff continuous_unitIntervalPathEnergy.measurable.aemeasurable measurableSet_Ici).mpr
    (ae_of_all _ fun f ↦ (by simp [unitIntervalPathEnergy]; positivity))

theorem ae_poissonSwitchBridgeEnergyPartialRawLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ), 0 ≤ x := by
  change ∀ᵐ x ∂(μ).map (poissonSwitchBridgeEnergyPartialSum N), 0 ≤ x
  exact (ae_map_iff (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.aemeasurable
    measurableSet_Ici).mpr (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

theorem ae_poissonSwitchBridgeEnergyRawLawWithRemainder_nonneg (N : ℕ) (R : ProbabilityMeasure ℝ)
    (hR : ∀ᵐ x ∂(R : Measure ℝ), 0 ≤ x) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ), 0 ≤ x :=
  ae_independentRealSumWithShiftLaw_nonneg le_rfl (ae_poissonSwitchBridgeEnergyPartialRawLaw_nonneg N) hR

theorem ae_poissonSwitchBridgeEnergyTwoGammaRawLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyTwoGammaRawLaw N : Measure ℝ), 0 ≤ x :=
  ae_independentRealSumWithShiftLaw_nonneg le_rfl
    (ae_poissonSwitchBridgeEnergyPartialRawLaw_nonneg N)
    (ae_poissonSwitchBridgeEnergyTwoGammaRemainderLaw_nonneg N)

theorem ae_poissonSwitchBridgeEnergyTwoGammaComparisonRawLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyTwoGammaComparisonRawLaw N : Measure ℝ), 0 ≤ x :=
  ae_independentRealSumWithShiftLaw_nonneg le_rfl
    (ae_poissonSwitchBridgeEnergyPartialRawLaw_nonneg N)
    (ae_poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw_nonneg N)

theorem integrable_id_poissonSwitchBridgeEnergyRawLaw :
    Integrable id (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) := by
  change Integrable id ((μ).map unitIntervalPathEnergy)
  rw [integrable_map_measure measurable_id.aestronglyMeasurable
    continuous_unitIntervalPathEnergy.measurable.aemeasurable]
  exact integrable_unitIntervalPathEnergy_and_integral_poissonSwitchBrownianBridgePathLaw.1

theorem integrable_id_poissonSwitchBridgeEnergyPartialRawLaw (N : ℕ) :
    Integrable id (poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ) := by
  change Integrable id ((μ).map (poissonSwitchBridgeEnergyPartialSum N))
  rw [integrable_map_measure measurable_id.aestronglyMeasurable
    (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.aemeasurable]
  exact (integrable_and_integral_poissonSwitchBridgeEnergyPartialSum N).1

theorem integrable_id_poissonSwitchBridgeEnergyRawLawWithRemainder (N : ℕ) (R : ProbabilityMeasure ℝ)
    (hR : Integrable id (R : Measure ℝ)) :
    Integrable id (poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ) :=
  (integrable_id_and_mean_independentRealSumWithShiftLaw 0
    (integrable_id_poissonSwitchBridgeEnergyPartialRawLaw N) hR).1

theorem integrable_id_poissonSwitchBridgeEnergyTwoGammaRemainderLaw (N : ℕ) :
    Integrable id (poissonSwitchBridgeEnergyTwoGammaRemainderLaw N : Measure ℝ) := by
  have h (b : Bool) : Integrable id (poissonSwitchBridgeEnergyTwoGammaComponent N b : Measure ℝ) :=
    integrable_id_gammaProbabilityMeasure (poissonSwitchBridgeEnergyTwoGammaShape_pos N b)
      (poissonSwitchBridgeEnergyTwoGammaScale_pos N b)
  exact (integrable_id_and_mean_independentRealSumWithShiftLaw
    (poissonSwitchBridgeEnergyTwoGammaShift N) (h false) (h true)).1

theorem integrable_id_poissonSwitchBridgeEnergyTwoGammaRawLaw (N : ℕ) :
    Integrable id (poissonSwitchBridgeEnergyTwoGammaRawLaw N : Measure ℝ) :=
  (integrable_id_and_mean_independentRealSumWithShiftLaw 0
    (integrable_id_poissonSwitchBridgeEnergyPartialRawLaw N)
    (integrable_id_poissonSwitchBridgeEnergyTwoGammaRemainderLaw N)).1

private theorem measurable_exp_neg_mul (u : ℝ) : Measurable (fun x : ℝ ↦ Real.exp (-u*x)) :=
  Real.continuous_exp.measurable.comp (measurable_id.const_mul _)

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLaw {u : ℝ} (hu : 0 ≤ u) :
    (∫ t, Real.exp (-u*t) ∂(poissonSwitchBridgeEnergyRawLaw : Measure ℝ)) = poissonSwitchBridgeEnergyLaplace u := by
  change (∫ t, Real.exp (-u*t) ∂(μ).map unitIntervalPathEnergy) = _
  rw [integral_map continuous_unitIntervalPathEnergy.measurable.aemeasurable
    (measurable_exp_neg_mul u).aestronglyMeasurable]
  exact integral_exp_neg_mul_poissonSwitchBrownianBridgeEnergy hu

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyPartialRawLaw (u : ℝ) (N : ℕ) :
    (∫ t, Real.exp (-u*t) ∂(poissonSwitchBridgeEnergyPartialRawLaw N : Measure ℝ)) =
      poissonSwitchBridgeEnergyPartialLaplace u N := by
  change (∫ t, Real.exp (-u*t) ∂(μ).map (poissonSwitchBridgeEnergyPartialSum N)) = _
  rw [integral_map (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.aemeasurable
    (measurable_exp_neg_mul u).aestronglyMeasurable]
  rfl

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLawWithRemainder (u : ℝ) (N : ℕ)
    (R : ProbabilityMeasure ℝ) :
    (∫ t, Real.exp (-u*t) ∂(poissonSwitchBridgeEnergyRawLawWithRemainder N R : Measure ℝ)) =
      poissonSwitchBridgeEnergyPartialLaplace u N*(∫ t, Real.exp (-u*t) ∂(R : Measure ℝ)) := by
  rw [poissonSwitchBridgeEnergyRawLawWithRemainder,integral_exp_neg_mul_independentRealSumWithShiftLaw,
    integral_exp_neg_mul_poissonSwitchBridgeEnergyPartialRawLaw,mul_zero,Real.exp_zero,one_mul]

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyTwoGammaRemainderLaw (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ t, Real.exp (-u*t) ∂(poissonSwitchBridgeEnergyTwoGammaRemainderLaw N : Measure ℝ)) =
      Real.exp (poissonSwitchBridgeEnergyTwoGammaOmittedLogLaplace u N) := by
  change (∫ t, Real.exp (-u*t) ∂(independentRealSumWithShiftLaw (poissonSwitchBridgeEnergyTwoGammaShift N)
    (poissonSwitchBridgeEnergyTwoGammaComponent N false) (poissonSwitchBridgeEnergyTwoGammaComponent N true) : Measure ℝ)) = _
  rw [integral_exp_neg_mul_independentRealSumWithShiftLaw]
  have h (b : Bool) :
      (∫ t, Real.exp (-u*t) ∂(poissonSwitchBridgeEnergyTwoGammaComponent N b : Measure ℝ)) =
      Real.exp (-poissonSwitchBridgeEnergyTwoGammaShape N b*
        Real.log (1+u*poissonSwitchBridgeEnergyTwoGammaScale N b)) :=
    integral_exp_neg_mul_realShapeGamma_scale (poissonSwitchBridgeEnergyTwoGammaShape_pos N b)
      (poissonSwitchBridgeEnergyTwoGammaScale_pos N b) hu
  rw [h false,h true,← Real.exp_add,← Real.exp_add]
  congr 1
  dsimp [poissonSwitchBridgeEnergyTwoGammaOmittedLogLaplace]
  ring

theorem integral_exp_neg_mul_poissonSwitchBridgeEnergyTwoGammaRawLaw (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ t, Real.exp (-u*t) ∂(poissonSwitchBridgeEnergyTwoGammaRawLaw N : Measure ℝ)) =
      poissonSwitchBridgeEnergyTwoGammaLaplace u N := by
  rw [poissonSwitchBridgeEnergyTwoGammaRawLaw,integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLawWithRemainder,
    integral_exp_neg_mul_poissonSwitchBridgeEnergyTwoGammaRemainderLaw N hu]
  rfl

theorem poissonSwitchBridgeEnergyRawLaw_laplace_sub_twoGammaRawLaw (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (∫ t, Real.exp (-u*t) ∂(poissonSwitchBridgeEnergyRawLaw : Measure ℝ))-
      (∫ t, Real.exp (-u*t) ∂(poissonSwitchBridgeEnergyTwoGammaRawLaw N : Measure ℝ)) =
        (32/6 : ℝ)*poissonSwitchBridgeEnergyQuadratureSixthDefect N*u^6*
          (∫ t, Real.exp (-u*t) ∂(poissonSwitchBridgeEnergyTwoGammaComparisonRawLaw N : Measure ℝ)) := by
  rw [integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLaw hu,
    integral_exp_neg_mul_poissonSwitchBridgeEnergyTwoGammaRawLaw N hu,
    twoGammaLaplace_bias_eq_comparisonRemainderLaplace N hu,
    poissonSwitchBridgeEnergyTwoGammaComparisonRawLaw,
    integral_exp_neg_mul_poissonSwitchBridgeEnergyRawLawWithRemainder]

end NHBandPoisson.PlanarPoissonSample
