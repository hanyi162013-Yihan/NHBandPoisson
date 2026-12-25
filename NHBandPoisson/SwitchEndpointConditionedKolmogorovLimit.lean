module

public import NHBandPoisson.SwitchEndpointConditionedExtremeReadouts
public import NHBandPoisson.UnitDyadicMaximumFromExtremePair

/-! The maximal absolute discrepancy retains the exact scaled
Kolmogorov law under upper count-threshold conditioning. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

namespace PlanarPoissonSample

theorem poissonCountNormalizedSwitchBridgeExtremePairLimitLaw_map_max :
    poissonCountNormalizedSwitchBridgeExtremePairLimitLaw.map (fun x ↦ max x.1 x.2) =
      poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw := by
  rw [← poissonCountNormalizedSwitchBridgePathLimitLaw_map_extremePair,
    ← poissonCountNormalizedSwitchBridgePathLimitLaw_map_norm]
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonCountNormalizedSwitchBridgePathLimitLaw:Measure C(unitInterval, ℝ))
  let T (x : ℝ × ℝ) := max x.1 x.2
  have hT : Continuous T := continuous_fst.max continuous_snd
  change (μ.map unitIntervalExtremePair).map T = μ.map norm
  rw [Measure.map_map hT.measurable continuous_unitIntervalExtremePair.measurable]
  congr 1
  funext f
  exact unitIntervalExtremePair_max_eq_norm f

theorem tendsto_conditioned_poissonSwitchMaximum_given_endpoint_gt (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeMaximum n)
      {p | a < poissonSwitchEndpointFluctuation n p}) atTop (𝓝 poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw) := by
  let T (x : ℝ × ℝ) := max x.1 x.2
  have hT : Continuous T := continuous_fst.max continuous_snd
  have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
    (tendsto_conditioned_poissonSwitchExtremePair_given_endpoint_gt a)
  rw [show poissonCountNormalizedSwitchBridgeExtremePairLimitLaw.map T =
    poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw from
    poissonCountNormalizedSwitchBridgeExtremePairLimitLaw_map_max] at h
  refine h.congr fun n ↦ ?_
  let D := {p | a < poissonSwitchEndpointFluctuation n p}
  change (conditionedObservationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n) D).map T = _
  rw [map_conditionedObservationLaw _ _ _ hT.measurable]
  have he : T ∘ poissonCountNormalizedRawSwitchBridgeExtremePair n =
      poissonCountNormalizedRawSwitchBridgeMaximum n :=
    funext fun p ↦ (poissonCountNormalizedRawSwitchBridgeMaximum_eq_max_extremePair n p).symm
  congr

theorem tendstoUniformly_poissonSwitchMaximumGivenEndpoint_gt (a : ℝ) :
    TendstoUniformly (fun n t ↦
      (conditionedObservationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeMaximum n)
        {p | a < poissonSwitchEndpointFluctuation n p}:Measure ℝ).real (Ioi t))
      poissonCountNormalizedSwitchBridgeKolmogorovTail atTop := by
  have h := tendstoUniformly_measureReal_Ioi_of_tendsto_of_singletons_null
    (tendsto_conditioned_poissonSwitchMaximum_given_endpoint_gt a)
    measure_poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw_singleton
  simpa only [measureReal_poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw_Ioi] using h

end PlanarPoissonSample

theorem poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw_map_max_eval (w : Bool) :
    poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw.map (fun g ↦ max (g w).1 (g w).2) =
      poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw := by
  rw [← poissonCountNormalizedSwitchBridgeExtremePairLimitLaw_map_max,
    ← poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw_eval w]
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw:Measure (Bool → ℝ × ℝ))
  let T (p : ℝ × ℝ) := max p.1 p.2
  have hT : Measurable T := measurable_fst.max measurable_snd
  change μ.map (fun g ↦ max (g w).1 (g w).2) = (μ.map (fun g ↦ g w)).map T
  rw [Measure.map_map hT (measurable_pi_apply w)]
  rfl

theorem tendsto_conditioned_bandSwitchMaximum_given_endpoint_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (v : Bool)
    (hLaw : Tendsto (fun n ↦ bandSwitchEndpointExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v)
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw)))
    (w : Bool) (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
      ((measurable_pi_apply w).comp (measurable_bandJointCountNormalizedRawSwitchBridgeMaximum (s n) (z n) (r n)))
      {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}) atTop
      (𝓝 poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw) := by
  let T (g : Bool → ℝ × ℝ) := max (g w).1 (g w).2
  have hT : Continuous T := ((continuous_apply w).fst).max ((continuous_apply w).snd)
  have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
    (tendsto_conditioned_bandSwitchExtremePair_given_endpoint_gt W L r s z v hLaw a)
  rw [show poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw.map T =
    poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw from
    poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw_map_max_eval w] at h
  refine h.congr fun n ↦ ?_
  let μ := matrixLaw (W n) (L n)
  let D := {A : BandMatrix (W n) (L n) | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}
  let F := bandJointCountNormalizedRawSwitchBridgeExtremePair (W:=W n) (L:=L n) (s n) (z n) (r n)
  let G := bandJointCountNormalizedRawSwitchBridgeMaximum (W:=W n) (L:=L n) (s n) (z n) (r n)
  have hF : Measurable F := measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair _ _ _
  have hG : Measurable G := measurable_bandJointCountNormalizedRawSwitchBridgeMaximum _ _ _
  change (conditionedObservationLaw μ hF D).map T =
    conditionedObservationLaw μ ((measurable_pi_apply w).comp hG) D
  rw [map_conditionedObservationLaw _ _ _ hT.measurable]
  have he : T ∘ F = (fun g ↦ g w) ∘ G := funext fun A ↦
    (bandJointCountNormalizedRawSwitchBridgeMaximum_eq_max_extremePair (s n) (z n) (r n) A w).symm
  congr

theorem tendstoUniformly_bandSwitchMaximumGivenEndpoint_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (v : Bool)
    (hLaw : Tendsto (fun n ↦ bandSwitchEndpointExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v)
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw)))
    (w : Bool) (a : ℝ) :
    TendstoUniformly (fun n t ↦
      (conditionedObservationLaw (matrixLaw (W n) (L n))
        ((measurable_pi_apply w).comp (measurable_bandJointCountNormalizedRawSwitchBridgeMaximum (s n) (z n) (r n)))
        {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}:Measure ℝ).real (Ioi t))
      poissonCountNormalizedSwitchBridgeKolmogorovTail atTop := by
  have h := tendstoUniformly_measureReal_Ioi_of_tendsto_of_singletons_null
    (tendsto_conditioned_bandSwitchMaximum_given_endpoint_gt W L r s z v hLaw w a)
    measure_poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw_singleton
  simpa only [measureReal_poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw_Ioi] using h

end NHBandPoisson
