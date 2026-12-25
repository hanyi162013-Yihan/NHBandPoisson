module

public import NHBandPoisson.BulkGrowingSwitchEndpointExtremePairLimit
public import NHBandPoisson.CountNormalizedSwitchBridgeRangeLimit
public import NHBandPoisson.ConditionedObservationMap
public import NHBandPoisson.UniformRealDistributionConvergence

/-! The explicit joint-extrema and Kuiper laws also govern
threshold-conditioned switch profiles. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

namespace PlanarPoissonSample

theorem tendsto_measureReal_poissonSwitchExtremePairGivenEndpoint_rectangle (a u v : ℝ) :
    Tendsto (fun n ↦ (conditionedObservationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n)
      {p | a < poissonSwitchEndpointFluctuation n p}:Measure (ℝ × ℝ)).real (Iic u ×ˢ Iic v))
      atTop (𝓝 (poissonCountNormalizedSwitchBridgeExtremePairCDF u v)) :=
  tendsto_measureReal_countNormalizedBridgeExtremePair_rectangle_of_tendsto
    (tendsto_conditioned_poissonSwitchExtremePair_given_endpoint_gt a) u v

theorem tendsto_conditioned_poissonSwitchRange_given_endpoint_gt (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeRange n)
      {p | a < poissonSwitchEndpointFluctuation n p}) atTop (𝓝 poissonCountNormalizedSwitchBridgeRangeLimitLaw) := by
  let T (x : ℝ × ℝ) := x.1+x.2
  have hT : Continuous T := continuous_fst.add continuous_snd
  have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
    (tendsto_conditioned_poissonSwitchExtremePair_given_endpoint_gt a)
  refine h.congr fun n ↦ ?_
  change (conditionedObservationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n)
    {p | a < poissonSwitchEndpointFluctuation n p}).map T = _
  rw [map_conditionedObservationLaw _ _ _ hT.measurable]
  rfl

theorem tendstoUniformly_poissonSwitchRangeGivenEndpoint_gt (a : ℝ) :
    TendstoUniformly (fun n t ↦
      (conditionedObservationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeRange n)
        {p | a < poissonSwitchEndpointFluctuation n p}:Measure ℝ).real (Ioi t))
      poissonCountNormalizedSwitchBridgeKuiperTail atTop := by
  have h := tendstoUniformly_measureReal_Ioi_of_tendsto_of_singletons_null
    (tendsto_conditioned_poissonSwitchRange_given_endpoint_gt a)
    measure_poissonCountNormalizedSwitchBridgeRangeLimitLaw_singleton
  simpa only [measureReal_poissonCountNormalizedSwitchBridgeRangeLimitLaw_Ioi] using h

end PlanarPoissonSample

theorem tendsto_measureReal_bandSwitchExtremePairGivenEndpoint_rectangle
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (v : Bool)
    (hLaw : Tendsto (fun n ↦ bandSwitchEndpointExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v)
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw)))
    (w : Bool) (a x y : ℝ) :
    Tendsto (fun n ↦
      (conditionedObservationLaw (matrixLaw (W n) (L n))
        ((measurable_pi_apply w).comp (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair (s n) (z n) (r n)))
        {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}:Measure (ℝ × ℝ)).real (Iic x ×ˢ Iic y))
      atTop (𝓝 (poissonCountNormalizedSwitchBridgeExtremePairCDF x y)) := by
  have h := (ProbabilityMeasure.continuous_map (continuous_apply w)).continuousAt.tendsto.comp
    (tendsto_conditioned_bandSwitchExtremePair_given_endpoint_gt W L r s z v hLaw a)
  rw [poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw_eval] at h
  refine (tendsto_measureReal_countNormalizedBridgeExtremePair_rectangle_of_tendsto h x y).congr fun n ↦ ?_
  change ((conditionedObservationLaw (matrixLaw (W n) (L n))
    (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair (s n) (z n) (r n))
    {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}).map
      (fun g ↦ g w):Measure (ℝ × ℝ)).real (Iic x ×ˢ Iic y) = _
  rw [map_conditionedObservationLaw _ _ _ (measurable_pi_apply w)]

theorem tendsto_conditioned_bandSwitchRange_given_endpoint_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (v : Bool)
    (hLaw : Tendsto (fun n ↦ bandSwitchEndpointExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v)
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw)))
    (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
      (measurable_bandJointCountNormalizedRawSwitchBridgeRange (s n) (z n) (r n))
      {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}) atTop
      (𝓝 poissonDiagonalCountNormalizedSwitchBridgeRangeLaw) := by
  let T (g : Bool → ℝ × ℝ) (w : Bool) := (g w).1+(g w).2
  have hT : Continuous T := continuous_pi fun w ↦ (continuous_fst.add continuous_snd).comp (continuous_apply w)
  have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
    (tendsto_conditioned_bandSwitchExtremePair_given_endpoint_gt W L r s z v hLaw a)
  refine h.congr fun n ↦ ?_
  change (conditionedObservationLaw (matrixLaw (W n) (L n))
    (measurable_bandJointCountNormalizedRawSwitchBridgeExtremePair (s n) (z n) (r n))
    {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}).map T = _
  rw [map_conditionedObservationLaw _ _ _ hT.measurable]
  rfl

theorem tendstoUniformly_bandSwitchRangeGivenEndpoint_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (v : Bool)
    (hLaw : Tendsto (fun n ↦ bandSwitchEndpointExtremePairLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v)
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonDiagonalCountNormalizedSwitchBridgeExtremePairLaw)))
    (w : Bool) (a : ℝ) :
    TendstoUniformly (fun n t ↦
      (conditionedObservationLaw (matrixLaw (W n) (L n))
        ((measurable_pi_apply w).comp (measurable_bandJointCountNormalizedRawSwitchBridgeRange (s n) (z n) (r n)))
        {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}:Measure ℝ).real (Ioi t))
      poissonCountNormalizedSwitchBridgeKuiperTail atTop := by
  have h := (ProbabilityMeasure.continuous_map (continuous_apply w)).continuousAt.tendsto.comp
    (tendsto_conditioned_bandSwitchRange_given_endpoint_gt W L r s z v hLaw a)
  rw [poissonDiagonalCountNormalizedSwitchBridgeRangeLaw_eval] at h
  have h' := tendstoUniformly_measureReal_Ioi_of_tendsto_of_singletons_null h
    measure_poissonCountNormalizedSwitchBridgeRangeLimitLaw_singleton
  simp_rw [measureReal_poissonCountNormalizedSwitchBridgeRangeLimitLaw_Ioi] at h'
  convert h' using 1
  funext n t
  change _ = ((conditionedObservationLaw (matrixLaw (W n) (L n))
    (measurable_bandJointCountNormalizedRawSwitchBridgeRange (s n) (z n) (r n))
    {A | a < bandJointSwitchEndpointFluctuation (s n) (z n) (r n) A v}).map
      (fun g ↦ g w):Measure ℝ).real (Ioi t)
  rw [map_conditionedObservationLaw _ _ _ (measurable_pi_apply w)]

end NHBandPoisson
