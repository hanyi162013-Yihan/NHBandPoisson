module

public import NHBandPoisson.PoissonCountNormalizedSwitchBridge
public import NHBandPoisson.PoissonSwitchBridgeEndpoint
public import NHBandPoisson.PartialSelfNormalizedObservationLaws

/-! The full-window count fluctuation and the observed-count
normalized Poisson bridge converge jointly to independent limits. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology ENNReal

namespace NHBandPoisson

theorem probabilityMeasure_prod_map_snd {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) {F : Y → Z} (hF : Measurable F) :
    (μ.prod ν).map (fun x ↦ (x.1,F x.2)) = μ.prod (ν.map F) := by
  apply ProbabilityMeasure.toMeasure_injective
  change ((μ:Measure X).prod (ν:Measure Y)).map (Prod.map id F) =
    (μ:Measure X).prod ((ν:Measure Y).map F)
  rw [← Measure.map_prod_map _ _ measurable_id hF,Measure.map_id]

namespace PlanarPoissonSample

def poissonSwitchEndpointFluctuation (n : ℕ) (p : State) : ℝ :=
  (poissonLineSwitchCountReal (n:ℝ) p-(4/Real.pi)*(n:ℝ))/Real.sqrt (n:ℝ)

theorem measurable_poissonSwitchEndpointFluctuation (n : ℕ) :
    Measurable (poissonSwitchEndpointFluctuation n) :=
  (((measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal).sub_const _).div_const _

theorem tendsto_poissonSwitchEndpointCountNormalizedBridgeLaw :
    Tendsto (fun n ↦ observationLaw law
      ((measurable_poissonSwitchEndpointFluctuation n).prodMk (measurable_poissonCountNormalizedSwitchBridgePath n)))
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgePathLimitLaw)) := by
  let Y := ℝ × C(unitInterval, ℝ)
  let Q := poissonSwitchGaussianLimitLaw.prod poissonSwitchBrownianBridgePathLaw
  let d (y : Y) (_ : Unit) := y
  let e (g : Unit → Y) := g ()
  let c := 4/Real.pi
  have hc : 0 < c := by unfold c; positivity
  let F (n : ℕ) (p : State) (_ : Unit) := unitIntervalEndpointBridge (poissonInterpolatedCenteredSwitchPath n p)
  let G (n : ℕ) (p : State) (_ : Unit) := poissonSwitchCountRealRate n p
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have he : Continuous e := continuous_apply ()
  have hF n : Measurable (F n) := Measurable.of_eval fun _ ↦
    continuous_unitIntervalEndpointBridge.measurable.comp (measurable_poissonInterpolatedCenteredSwitchPath n)
  have hG n : Measurable (G n) := Measurable.of_eval fun _ ↦ measurable_poissonSwitchCountRealRate n
  have hRate : ∀ᵐ p ∂law, Tendsto (fun n ↦ G n p) atTop (𝓝 (fun _ ↦ c)) :=
    ae_tendsto_poissonLineSwitchRate_nat.mono fun p hp ↦ tendsto_pi_nhds.mpr fun _ ↦ hp
  have hRaw : Tendsto (fun n ↦ observationLaw law (hF n)) atTop (𝓝 (Q.map d)) := by
    refine (((ProbabilityMeasure.continuous_map hd).continuousAt.tendsto).comp
      tendsto_poissonSwitchEndpointBridgeLaw).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change ((law.map (poissonInterpolatedCenteredSwitchPath n)).map unitIntervalEndpointBridge).map d =
      law.map (F n)
    rw [Measure.map_map continuous_unitIntervalEndpointBridge.measurable (measurable_poissonInterpolatedCenteredSwitchPath n),
      Measure.map_map hd.measurable (continuous_unitIntervalEndpointBridge.measurable.comp
        (measurable_poissonInterpolatedCenteredSwitchPath n))]
    rfl
  let N (g : Unit → Y) (i : Unit) := ((g i).1,(Real.sqrt c)⁻¹ • (g i).2)
  let T (y : Y) := (y.1,(Real.sqrt c)⁻¹ • y.2)
  have hT : Continuous T := continuous_fst.prodMk (continuous_snd.const_smul (Real.sqrt c)⁻¹)
  have hN : Continuous N := continuous_pi fun i ↦ hT.comp (continuous_apply i)
  have h := tendsto_observationLaw_keep_coord_invSqrt_smul_of_ae_tendsto_rate law hF hG hc hRate hRaw
  have hLimit : ((Q.map d).map N).map e =
      poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgePathLimitLaw := by
    have hS : Measurable (fun f : C(unitInterval, ℝ) ↦ (Real.sqrt c)⁻¹ • f) :=
      (continuous_id.const_smul (Real.sqrt c)⁻¹).measurable
    rw [show poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgePathLimitLaw =
      Q.map T from (probabilityMeasure_prod_map_snd _ _ hS).symm]
    apply ProbabilityMeasure.toMeasure_injective
    change ((((Q:Measure Y).map d).map N).map e) = (Q:Measure Y).map T
    rw [Measure.map_map hN.measurable hd.measurable,
      Measure.map_map he.measurable (hN.measurable.comp hd.measurable)]
    rfl
  let P (n : ℕ) (p : State) :=
    (poissonInterpolatedCenteredSwitchPath n p 1,poissonCountNormalizedSwitchBridgePath n p)
  have hP n : Measurable (P n) := ((ContinuousMap.measurable_eval (1:unitInterval)).comp
    (measurable_poissonInterpolatedCenteredSwitchPath n)).prodMk (measurable_poissonCountNormalizedSwitchBridgePath n)
  have hPConv : Tendsto (fun n ↦ observationLaw law (hP n)) atTop
      (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgePathLimitLaw)) := by
    change Tendsto _ atTop (𝓝 ((Q.map d).map N)) at h
    have h' := (ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp h
    rw [hLimit] at h'
    refine h'.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (law.map (fun p i ↦ ((F n p i).1,(Real.sqrt (G n p i))⁻¹ • (F n p i).2))).map e =
      law.map (P n)
    rw [Measure.map_map he.measurable (measurable_keep_coord_invSqrt_smul_observation (hF n) (hG n))]
    rfl
  refine tendsto_observationLaw_of_ae_eventually_eq law hP
    (fun n ↦ (measurable_poissonSwitchEndpointFluctuation n).prodMk (measurable_poissonCountNormalizedSwitchBridgePath n))
    ?_ hPConv
  exact ae_poissonInterpolatedCenteredSwitchPath_one_eq.mono fun p hp ↦
    Eventually.of_forall fun n ↦ Prod.ext (hp n) rfl

end PlanarPoissonSample

end NHBandPoisson
