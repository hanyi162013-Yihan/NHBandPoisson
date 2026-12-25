module

public import NHBandPoisson.SwitchEmpiricalInverseJointPathLimit
public import NHBandPoisson.PoissonCountNormalizedSwitchEndpointBridge
public import NHBandPoisson.SwitchEndpointConditionedLaws

/-! The Poisson empirical and quantile paths have their joint
bridge limit even after conditioning on the total count fluctuation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_poissonSwitchEndpointEmpiricalInversePathPairLaw (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ observationLaw law ((measurable_poissonSwitchEndpointFluctuation n).prodMk
      (measurable_poissonDyadicCountNormalizedSwitchEmpiricalInversePathPair (m n) n))) atTop
      (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonCountNormalizedSwitchEmpiricalInversePathPairLimitLaw)) := by
  let d (f : C(unitInterval, ℝ)) (_ : Unit) := f
  let Q := poissonCountNormalizedSwitchBridgePathLimitLaw
  let Z := poissonSwitchEndpointFluctuation
  let G (n : ℕ) (p : State) (_ : Unit) := poissonCountNormalizedSwitchBridgePath n p
  let F (n : ℕ) (p : State) (_ : Unit) := poissonSwitchEmpiricalCDF n p
  let R (n : ℕ) (p : State) (_ : Unit) := Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)
  let T (x : ℝ × C(unitInterval, ℝ)) := (x.1,d x.2)
  have hd : Continuous d := continuous_pi fun _ ↦ continuous_id
  have hT : Continuous T := continuous_fst.prodMk (hd.comp continuous_snd)
  have hG n : Measurable (G n) := Measurable.of_eval fun _ ↦ measurable_poissonCountNormalizedSwitchBridgePath n
  have hZ n : Measurable (Z n) := measurable_poissonSwitchEndpointFluctuation n
  have hA : ∀ᵐ p ∂law, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |R n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε :=
    ae_eventually_uniform_poissonSwitchEmpiricalCDF_sub_path_lt.mono fun _ hp ε hε ↦
      (hp ε hε).mono fun _ hn _ u ↦ hn u
  have hLaw : Tendsto (fun n ↦ observationLaw law ((hZ n).prodMk (hG n))) atTop
      (𝓝 (poissonSwitchGaussianLimitLaw.prod (Q.map d))) := by
    rw [← probabilityMeasure_prod_map_snd _ _ hd.measurable]
    refine ((ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
      tendsto_poissonSwitchEndpointCountNormalizedBridgeLaw).congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (law.map (fun p ↦ (Z n p,poissonCountNormalizedSwitchBridgePath n p))).map T =
      law.map (fun p ↦ (Z n p,G n p))
    rw [Measure.map_map hT.measurable ((hZ n).prodMk (measurable_poissonCountNormalizedSwitchBridgePath n))]
    rfl
  have h := tendsto_jointEmpiricalInversePairPathLaw_of_tight_path_approximation law m hm Z hZ F
    (fun n p _ ↦ monotone_poissonSwitchEmpiricalCDF n p) R G hG
    (fun n p _ ↦ poissonCountNormalizedSwitchBridgePath_zero_one n p)
    (ae_tendsto_sqrt_poissonLineSwitchCountReal_nat.mono fun _ hp _ ↦ hp) hA
    (fun n _ ↦ Real.continuous_sqrt.measurable.comp
      ((measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal))
    (fun n _ ↦ measurable_poissonSwitchEmpiricalCDF n) hLaw
  rw [probabilityMeasure_prod_map_snd _ _ continuous_empiricalInverseProxyPair.measurable] at h
  exact h

theorem tendsto_conditioned_poissonSwitchEmpiricalInversePathPair_given_endpoint_gt
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) (a : ℝ) :
    Tendsto (fun n ↦ conditionedObservationLaw law (measurable_poissonDyadicCountNormalizedSwitchEmpiricalInversePathPair (m n) n)
      {p | a < poissonSwitchEndpointFluctuation n p}) atTop
      (𝓝 poissonCountNormalizedSwitchEmpiricalInversePathPairLimitLaw) :=
  tendsto_conditionedObservationLaw_of_gaussian_joint_limit (fun _ ↦ law)
    measurable_poissonSwitchEndpointFluctuation
    (fun n ↦ measurable_poissonDyadicCountNormalizedSwitchEmpiricalInversePathPair (m n) n)
    (tendsto_poissonSwitchEndpointEmpiricalInversePathPairLaw m hm) a

end NHBandPoisson.PlanarPoissonSample
