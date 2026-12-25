module

public import NHBandPoisson.PoissonSwitchEndpointEmpiricalInverseLimit
public import NHBandPoisson.JointSwitchExtremePairApproximation

/-! The two actual signed extrema retain their bridge law after
conditioning on the total Poisson switch count fluctuation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_poissonSwitchEndpointExtremePairLaw :
    Tendsto (fun n ↦ observationLaw law ((measurable_poissonSwitchEndpointFluctuation n).prodMk
      (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n))) atTop
      (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeExtremePairLimitLaw)) := by
  let d (f : C(unitInterval, ℝ)) (_ : Unit) := f
  let Q := poissonCountNormalizedSwitchBridgePathLimitLaw
  let Z := poissonSwitchEndpointFluctuation
  let G (n : ℕ) (p : State) (_ : Unit) := poissonCountNormalizedSwitchBridgePath n p
  let F (n : ℕ) (p : State) (_ : Unit) (t : unitInterval) := poissonCountNormalizedRawSwitchBridgeProfile n p t
  let T (x : ℝ × C(unitInterval, ℝ)) := (x.1,d x.2)
  let U (x : ℝ × (Unit → C(unitInterval, ℝ))) := (x.1,fun j ↦ unitIntervalExtremePair (x.2 j))
  let E (x : ℝ × (Unit → ℝ × ℝ)) := (x.1,x.2 ())
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hT : Continuous T := continuous_fst.prodMk (hd.comp continuous_snd)
  have hE : Continuous E := continuous_fst.prodMk ((continuous_apply ()).comp continuous_snd)
  have hU : Continuous U := continuous_fst.prodMk (continuous_pi fun j ↦
    continuous_unitIntervalExtremePair.comp ((continuous_apply j).comp continuous_snd))
  have hG n : Measurable (G n) := Measurable.of_eval fun _ ↦ measurable_poissonCountNormalizedSwitchBridgePath n
  have hZ n : Measurable (Z n) := measurable_poissonSwitchEndpointFluctuation n
  have hF (n : ℕ) (j : Unit) (t : unitInterval) : Measurable (fun p ↦ F n p j t) :=
    ((Real.continuous_sqrt.measurable.comp (measurable_poissonSwitchCountRealRate n)).inv).mul
      (measurable_poissonRawSwitchBridgeProfile_eval n t)
  have hA : ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j t, |F n p j t-G n p j t| < ε := by
    filter_upwards [ae_eventually_uniform_poissonSwitchEmpiricalCDF_sub_path_lt] with p hp
    intro ε hε
    filter_upwards [hp ε hε] with n hn j t
    change |poissonCountNormalizedRawSwitchBridgeProfile n p t-poissonCountNormalizedSwitchBridgePath n p t| < ε
    rw [← poissonSwitchEmpiricalCDF_discrepancy_eq]
    exact hn t
  have hLaw : Tendsto (fun n ↦ observationLaw law ((hZ n).prodMk (hG n))) atTop
      (𝓝 (poissonSwitchGaussianLimitLaw.prod (Q.map d))) := by
    rw [← probabilityMeasure_prod_map_snd _ _ hd.measurable]
    refine ((ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
      tendsto_poissonSwitchEndpointCountNormalizedBridgeLaw).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (law.map (fun p ↦ (Z n p,poissonCountNormalizedSwitchBridgePath n p))).map T =
      law.map (fun p ↦ (Z n p,G n p))
    rw [Measure.map_map hT.measurable ((hZ n).prodMk (measurable_poissonCountNormalizedSwitchBridgePath n))]
    rfl
  have h := tendsto_jointDyadicExtremePairLaw_of_path_approximation law Z hZ G hG F
    (fun n j m i ↦ hF n j (unitDyadicGrid m i))
    (fun n p _ ↦ (poissonCountNormalizedSwitchBridgePath_zero_one n p).2) hA hLaw
  let B := poissonSwitchGaussianLimitLaw.prod (Q.map d)
  have hLimit : (B.map U).map E =
      poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeExtremePairLimitLaw := by
    unfold B
    rw [← probabilityMeasure_prod_map_snd _ _ hd.measurable,
      ← poissonCountNormalizedSwitchBridgePathLimitLaw_map_extremePair,
      ← probabilityMeasure_prod_map_snd _ _ continuous_unitIntervalExtremePair.measurable]
    apply ProbabilityMeasure.toMeasure_injective
    let M := ((poissonSwitchGaussianLimitLaw.prod Q) : Measure (ℝ × C(unitInterval, ℝ)))
    let K (x : ℝ × C(unitInterval, ℝ)) := (x.1,unitIntervalExtremePair x.2)
    change (((M.map T).map U).map E) = M.map K
    rw [Measure.map_map hU.measurable hT.measurable,
      Measure.map_map hE.measurable (hU.measurable.comp hT.measurable)]
    rfl
  change Tendsto _ atTop (𝓝 (B.map U)) at h
  have h' := (ProbabilityMeasure.continuous_map hE).continuousAt.tendsto.comp h
  rw [hLimit] at h'
  refine h'.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let H (p : State) (_ : Unit) := unitDyadicExtremePair (F n p ())
  have hH : Measurable H := Measurable.of_eval fun _ ↦
    measurable_unitDyadicExtremePair (fun m i ↦ hF n () (unitDyadicGrid m i))
  change (law.map (fun p ↦ (Z n p,H p))).map E =
    law.map (fun p ↦ (Z n p,poissonCountNormalizedRawSwitchBridgeExtremePair n p))
  rw [Measure.map_map hE.measurable ((hZ n).prodMk hH)]
  congr 1
  funext p
  apply Prod.ext
  · rfl
  · change unitDyadicExtremePair (poissonCountNormalizedRawSwitchBridgeProfile n p) = _
    exact unitDyadicExtremePair_mul_of_nonneg (by positivity) _

theorem tendsto_conditioned_poissonSwitchExtremePair_given_endpoint_gt (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n)
      {p | a < poissonSwitchEndpointFluctuation n p}) atTop
      (𝓝 poissonCountNormalizedSwitchBridgeExtremePairLimitLaw) :=
  tendsto_conditionedObservationLaw_of_gaussian_joint_limit (fun _ ↦ law) measurable_poissonSwitchEndpointFluctuation
    measurable_poissonCountNormalizedRawSwitchBridgeExtremePair tendsto_poissonSwitchEndpointExtremePairLaw a

end NHBandPoisson.PlanarPoissonSample
