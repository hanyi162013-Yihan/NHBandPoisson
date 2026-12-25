module

public import NHBandPoisson.PoissonSwitchEmpiricalCDF

/-! The signed empirical quantile discrepancies are the reflected
pair of location-CDF discrepancies. Their joint limit is unchanged by
exchanging the two directions of the bridge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonCountNormalizedSwitchQuantileExtremePair (n : ℕ) (p : State) : ℝ × ℝ :=
  unitIntervalScaledDiscrepancyExtrema (Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p))
    (poissonSwitchEmpiricalQuantile n p)

theorem poissonCountNormalizedSwitchQuantileExtremePair_eq_csSup (n : ℕ) (p : State) :
    poissonCountNormalizedSwitchQuantileExtremePair n p =
      (sSup (range fun u : unitInterval ↦ poissonCountNormalizedSwitchQuantileDiscrepancy n p u),
        sSup (range fun u : unitInterval ↦ -poissonCountNormalizedSwitchQuantileDiscrepancy n p u)) :=
  rfl

theorem poissonCountNormalizedSwitchQuantileExtremePair_eq_swap (n : ℕ) (p : State) :
    poissonCountNormalizedSwitchQuantileExtremePair n p =
      (poissonCountNormalizedRawSwitchBridgeExtremePair n p).swap := by
  unfold poissonCountNormalizedSwitchQuantileExtremePair poissonSwitchEmpiricalQuantile
  rw [unitIntervalScaledDiscrepancyExtrema_generalizedInverse (monotone_poissonSwitchEmpiricalCDF n p)
    (Real.sqrt_nonneg _),poissonCountNormalizedRawSwitchBridgeExtremePair_eq_csSup]
  unfold unitIntervalScaledDiscrepancyExtrema
  simp only [poissonSwitchEmpiricalCDF_discrepancy_eq]

theorem measurable_poissonCountNormalizedSwitchQuantileExtremePair (n : ℕ) :
    Measurable (poissonCountNormalizedSwitchQuantileExtremePair n) := by
  have he : poissonCountNormalizedSwitchQuantileExtremePair n =
      Prod.swap ∘ poissonCountNormalizedRawSwitchBridgeExtremePair n :=
    funext (poissonCountNormalizedSwitchQuantileExtremePair_eq_swap n)
  rw [he]
  exact measurable_swap.comp (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n)

theorem poissonSwitchBrownianBridgeExtremePairLaw_map_swap :
    poissonSwitchBrownianBridgeExtremePairLaw.map Prod.swap =
      poissonSwitchBrownianBridgeExtremePairLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let N (f : C(unitInterval, ℝ)) := -f
  have hN : Measurable N := continuous_neg.measurable
  have hSym : μ.map N = μ :=
    congrArg ProbabilityMeasure.toMeasure poissonSwitchBrownianBridgePathLaw_map_neg
  have he : Prod.swap ∘ unitIntervalExtremePair = unitIntervalExtremePair ∘ N := by
    funext f
    simp [unitIntervalExtremePair,N]
  change (μ.map unitIntervalExtremePair).map Prod.swap = μ.map unitIntervalExtremePair
  rw [Measure.map_map measurable_swap continuous_unitIntervalExtremePair.measurable,he,
    ← Measure.map_map continuous_unitIntervalExtremePair.measurable hN,hSym]

theorem poissonCountNormalizedSwitchBridgeExtremePairLimitLaw_map_swap :
    poissonCountNormalizedSwitchBridgeExtremePairLimitLaw.map Prod.swap =
      poissonCountNormalizedSwitchBridgeExtremePairLimitLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
  let K (p : ℝ × ℝ) := (Real.sqrt (4/Real.pi))⁻¹ • p
  have hK : Measurable K := (continuous_id.const_smul (Real.sqrt (4/Real.pi))⁻¹).measurable
  have hSym : μ.map Prod.swap = μ :=
    congrArg ProbabilityMeasure.toMeasure poissonSwitchBrownianBridgeExtremePairLaw_map_swap
  have he : Prod.swap ∘ K = K ∘ Prod.swap := by funext p; cases p; rfl
  change (μ.map K).map Prod.swap = μ.map K
  rw [Measure.map_map measurable_swap hK,he,← Measure.map_map hK measurable_swap,hSym]

theorem tendsto_poissonCountNormalizedSwitchQuantileExtremePairLaw :
    Tendsto (fun n ↦ observationLaw law (measurable_poissonCountNormalizedSwitchQuantileExtremePair n))
      atTop (𝓝 poissonCountNormalizedSwitchBridgeExtremePairLimitLaw) := by
  have h := (ProbabilityMeasure.continuous_map continuous_swap).continuousAt.tendsto.comp
    tendsto_poissonCountNormalizedRawSwitchBridgeExtremePairLaw
  rw [poissonCountNormalizedSwitchBridgeExtremePairLimitLaw_map_swap] at h
  refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (law.map (poissonCountNormalizedRawSwitchBridgeExtremePair n)).map Prod.swap =
    law.map (poissonCountNormalizedSwitchQuantileExtremePair n)
  rw [Measure.map_map measurable_swap (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n)]
  congr 1
  exact (funext (poissonCountNormalizedSwitchQuantileExtremePair_eq_swap n)).symm

theorem tendsto_measureReal_poissonCountNormalizedSwitchQuantileExtremePair_rectangle (u v : ℝ) :
    Tendsto (fun n ↦ law.real (poissonCountNormalizedSwitchQuantileExtremePair n ⁻¹' (Iic u ×ˢ Iic v))) atTop
      (𝓝 (poissonCountNormalizedSwitchBridgeExtremePairCDF u v)) := by
  refine (tendsto_measureReal_countNormalizedBridgeExtremePair_rectangle_of_tendsto
    tendsto_poissonCountNormalizedSwitchQuantileExtremePairLaw u v).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal
    (Measure.map_apply (measurable_poissonCountNormalizedSwitchQuantileExtremePair n)
      (measurableSet_Iic.prod measurableSet_Iic))

end NHBandPoisson.PlanarPoissonSample
