module

public import NHBandPoisson.PoissonCountNormalizedSwitchEndpointBridge
public import NHBandPoisson.SwitchProfileEnergyLimit
public import NHBandPoisson.JointProfileEnergyObservationLimit

/-! The actual empirical energy and the total count fluctuation
have a product limit in the Poisson model. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_poissonSwitchEndpointEnergyLaw :
    Tendsto (fun n ↦ observationLaw law
      ((measurable_poissonSwitchEndpointFluctuation n).prodMk (measurable_poissonCountNormalizedSwitchProfileEnergy n)))
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeEnergyLimitLaw)) := by
  let Y := ℝ × C(unitInterval, ℝ)
  let Q := poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgePathLimitLaw
  let d (x : Y) := (x.1,fun _ : Unit ↦ x.2)
  let G (n : ℕ) (p : State) (_ : Unit) := poissonCountNormalizedSwitchBridgePath n p
  let F (n : ℕ) (p : State) (_ : Unit) := poissonSwitchEmpiricalCDF n p
  let r (n : ℕ) (p : State) (_ : Unit) := Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)
  let Z := poissonSwitchEndpointFluctuation
  let T (x : ℝ × (Unit → C(unitInterval, ℝ))) := (x.1,fun j ↦ unitIntervalPathEnergy (x.2 j))
  let D (x : ℝ × (Unit → ℝ)) := (x.1,x.2 ())
  let U (x : Y) := (x.1,unitIntervalPathEnergy x.2)
  have hd : Continuous d := continuous_fst.prodMk (continuous_pi fun _ ↦ continuous_snd)
  have hT : Continuous T := continuous_fst.prodMk (continuous_pi fun j ↦
    continuous_unitIntervalPathEnergy.comp ((continuous_apply j).comp continuous_snd))
  have hD : Continuous D := continuous_fst.prodMk ((continuous_apply ()).comp continuous_snd)
  have hG n : Measurable (G n) := Measurable.of_eval fun _ ↦ measurable_poissonCountNormalizedSwitchBridgePath n
  have hZ n : Measurable (Z n) := measurable_poissonSwitchEndpointFluctuation n
  have hA : ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε :=
    ae_eventually_uniform_poissonSwitchEmpiricalCDF_sub_path_lt.mono fun _ hp ε hε ↦
      (hp ε hε).mono fun _ hn _ u ↦ hn u
  have hLaw : Tendsto (fun n ↦ observationLaw law ((hZ n).prodMk (hG n))) atTop (𝓝 (Q.map d)) := by
    refine ((ProbabilityMeasure.continuous_map hd).continuousAt.tendsto.comp
      tendsto_poissonSwitchEndpointCountNormalizedBridgeLaw).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (law.map (fun p ↦ (Z n p,poissonCountNormalizedSwitchBridgePath n p))).map d =
      law.map (fun p ↦ (Z n p,G n p))
    rw [Measure.map_map hd.measurable ((hZ n).prodMk (measurable_poissonCountNormalizedSwitchBridgePath n))]
    rfl
  have h := tendsto_jointProfileEnergyLaw_of_tight_path_approximation law F
    (fun n p _ ↦ monotone_poissonSwitchEmpiricalCDF n p) r
    (fun n _ ↦ Real.continuous_sqrt.measurable.comp
      ((measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal))
    (fun n _ m i ↦ measurable_poissonSwitchEmpiricalCDF n (unitDyadicGrid m i)) G hG Z hZ hA hLaw
  have hEq : ((Q.map d).map T).map D =
      poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeEnergyLimitLaw := by
    rw [show poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchBridgeEnergyLimitLaw =
      Q.map U from (probabilityMeasure_prod_map_snd _ _ continuous_unitIntervalPathEnergy.measurable).symm]
    apply ProbabilityMeasure.toMeasure_injective
    change ((((Q:Measure Y).map d).map T).map D) = (Q:Measure Y).map U
    rw [Measure.map_map hT.measurable hd.measurable,
      Measure.map_map hD.measurable (hT.measurable.comp hd.measurable)]
    rfl
  change Tendsto _ atTop (𝓝 ((Q.map d).map T)) at h
  have h' := (ProbabilityMeasure.continuous_map hD).continuousAt.tendsto.comp h
  rw [hEq] at h'
  refine h'.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  let A := poissonCountNormalizedSwitchProfileEnergy n
  change (law.map (fun p ↦ (Z n p,fun _ : Unit ↦ A p))).map D = law.map (fun p ↦ (Z n p,A p))
  rw [Measure.map_map hD.measurable ((hZ n).prodMk
    (Measurable.of_eval fun _ ↦ measurable_poissonCountNormalizedSwitchProfileEnergy n))]
  rfl

end NHBandPoisson.PlanarPoissonSample
