module

public import NHBandPoisson.PoissonSwitchBridgeMarginals

/-! The endpoint is independent of the whole Brownian bridge.
Finite Gaussian orthogonality extends through the dyadic cylinders. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem covariance_poissonSwitchBrownianPathEval {k : ℕ}
    (t : Fin (k+1) → unitInterval) (hT : Monotone t) (h₀ : t 0 = 0)
    (i j : Fin (k+1)) :
    cov[fun f : C(unitInterval, ℝ) ↦ f (t i),fun f ↦ f (t j);(poissonSwitchBrownianPathLaw:Measure _)] =
      poissonSwitchVarianceRate*min (t i:ℝ) (t j:ℝ) := by
  have h := (poissonSwitchBrownianPathLaw_gaussian_marginal t hT h₀).2.2 i j
  change cov[fun x ↦ x i,fun x ↦ x j;(poissonSwitchBrownianPathLaw:Measure _).map
    (poissonInterpolatedSwitchPathEval t)] = _ at h
  rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable
    (continuous_poissonInterpolatedSwitchPathEval t).measurable.aemeasurable] at h
  exact h

private theorem hasGaussianLaw_poissonSwitchBrownianPathEval {k : ℕ}
    (t : Fin (k+1) → unitInterval) (hT : Monotone t) (h₀ : t 0 = 0) :
    HasGaussianLaw (poissonInterpolatedSwitchPathEval t) (poissonSwitchBrownianPathLaw:Measure _) where
  aemeasurable := (continuous_poissonInterpolatedSwitchPathEval t).measurable.aemeasurable
  isGaussian_map := (poissonSwitchBrownianPathLaw_gaussian_marginal t hT h₀).1

set_option maxHeartbeats 6000000 in
theorem indepFun_poissonSwitchBrownianEndpoint_bridgeEval {k : ℕ}
    (t : Fin (k+1) → unitInterval) (hT : Monotone t) (h₀ : t 0 = 0) (h₁ : t (Fin.last k) = 1) :
    IndepFun (fun f : C(unitInterval, ℝ) ↦ f 1)
      (poissonInterpolatedSwitchPathEval t ∘ unitIntervalBridge) (poissonSwitchBrownianPathLaw:Measure _) := by
  let μ := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
  let X (i : Fin (k+1)) (f : C(unitInterval, ℝ)) := f (t i)
  let j₀ := Fin.last k
  let Y (i : Fin (k+1)) (f : C(unitInterval, ℝ)) := X i f-(t i:ℝ)*X j₀ f
  let D₀ : (Fin (k+1) → ℝ) →L[ℝ] (Fin 1 → ℝ) :=
    ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj (R:=ℝ) j₀
  let D := D₀.prod (unitIntervalBridgeEvalLinear t)
  have hG := hasGaussianLaw_poissonSwitchBrownianPathEval t hT h₀
  have hX i : MemLp (X i) 2 μ := (hG.eval i).memLp_two
  have hGY : HasGaussianLaw (fun f ↦ ((fun _ : Fin 1 ↦ X j₀ f),fun i ↦ Y i f)) μ := hG.map_fun D
  have hCov (i : Fin (k+1)) : cov[X j₀,Y i;μ] = 0 := by
    change cov[X j₀,X i-(fun f ↦ (t i:ℝ)*X j₀ f);μ] = 0
    rw [covariance_sub_right (hX j₀) (hX i) ((hX j₀).const_mul _),covariance_const_mul_right]
    have he₁ := covariance_poissonSwitchBrownianPathEval t hT h₀ j₀ i
    have he₂ := covariance_poissonSwitchBrownianPathEval t hT h₀ j₀ j₀
    change cov[X j₀,X i;μ] = _ at he₁
    change cov[X j₀,X j₀;μ] = _ at he₂
    rw [he₁,he₂,show t j₀ = 1 from h₁,show ((1:unitInterval):ℝ) = 1 from rfl,
      min_eq_right (t i).2.2,min_self]
    ring
  have hI := (hGY.indepFun_of_covariance_eval (fun _ i ↦ hCov i)).comp
    (measurable_pi_apply (0:Fin 1)) (measurable_id : Measurable (id : (Fin (k+1) → ℝ) → _))
  have hA : (fun f : C(unitInterval, ℝ) ↦ X j₀ f) = fun f ↦ f 1 := by
    funext f
    exact congrArg f h₁
  have hB : (fun f i ↦ Y i f) = poissonInterpolatedSwitchPathEval t ∘ unitIntervalBridge := by
    funext f i
    change X i f-(t i:ℝ)*X j₀ f = unitIntervalBridge f (t i)
    rw [unitIntervalBridge_apply]
    exact congrArg (fun x : ℝ ↦ X i f-(t i:ℝ)*x) (congrArg f h₁)
  change IndepFun (fun f ↦ X j₀ f) (fun f i ↦ Y i f) μ at hI
  rw [hA,hB] at hI
  exact hI

theorem indepFun_poissonSwitchBrownianEndpoint_bridge :
    IndepFun (fun f : C(unitInterval, ℝ) ↦ f 1)
      unitIntervalBridge (poissonSwitchBrownianPathLaw:Measure _) := by
  apply indepFun_of_unitDyadicPathEval continuous_unitIntervalBridge.measurable
  intro m
  exact indepFun_poissonSwitchBrownianEndpoint_bridgeEval (unitDyadicGrid m)
    (monotone_unitDyadicGrid m) (unitDyadicGrid_zero m) (unitDyadicGrid_last m)

theorem poissonSwitchBrownianPathLaw_eval_one :
    poissonSwitchBrownianPathLaw.map (fun f : C(unitInterval, ℝ) ↦ f 1) = poissonSwitchGaussianLimitLaw := by
  let μ := (poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ))
  let U (f : C(unitInterval, ℝ)) := f 1
  let t := unitDyadicGrid 0
  let j : Fin (2^0+1) := Fin.last (2^0)
  have hj : t j = 1 := unitDyadicGrid_last 0
  let E := poissonInterpolatedSwitchPathEval t
  have hE : Measurable E := (continuous_poissonInterpolatedSwitchPathEval t).measurable
  have hG := (hasGaussianLaw_poissonSwitchBrownianPathEval t
    (monotone_unitDyadicGrid 0) (unitDyadicGrid_zero 0)).eval j
  have hUE : (fun f : C(unitInterval, ℝ) ↦ E f j) = U := by
    funext f
    exact congrArg f hj
  change HasGaussianLaw (fun f ↦ E f j) μ at hG
  rw [hUE] at hG
  have hMean : (∫ f, U f ∂μ) = 0 := by
    have h := (poissonSwitchBrownianPathLaw_gaussian_marginal t
      (monotone_unitDyadicGrid 0) (unitDyadicGrid_zero 0)).2.1 j
    change (∫ x : Fin (2^0+1) → ℝ, x j ∂μ.map E) = 0 at h
    rw [integral_map hE.aemeasurable (measurable_pi_apply j).aestronglyMeasurable] at h
    rwa [hUE] at h
  have hVar : Var[U;μ] = poissonSwitchVarianceRate := by
    have h := covariance_poissonSwitchBrownianPathEval t
      (monotone_unitDyadicGrid 0) (unitDyadicGrid_zero 0) j j
    rw [hj] at h
    change cov[U,U;μ] = poissonSwitchVarianceRate*min (1:ℝ) 1 at h
    rw [covariance_self hG.aemeasurable,min_self,mul_one] at h
    exact h
  apply ProbabilityMeasure.toMeasure_injective
  change μ.map U = gaussianReal 0 poissonSwitchVarianceRate.toNNReal
  rw [hG.map_eq_gaussianReal,hMean,hVar]

def unitIntervalEndpointBridge (f : C(unitInterval, ℝ)) : ℝ × C(unitInterval, ℝ) :=
  (f 1,unitIntervalBridge f)

theorem continuous_unitIntervalEndpointBridge : Continuous unitIntervalEndpointBridge :=
  (continuous_eval_const (1:unitInterval)).prodMk continuous_unitIntervalBridge

theorem poissonSwitchBrownianPathLaw_map_endpointBridge :
    poissonSwitchBrownianPathLaw.map unitIntervalEndpointBridge =
      poissonSwitchGaussianLimitLaw.prod poissonSwitchBrownianBridgePathLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  have hI := indepFun_poissonSwitchBrownianEndpoint_bridge.map_prod_eq_prod_map_map
    (ContinuousMap.measurable_eval (1:unitInterval)).aemeasurable continuous_unitIntervalBridge.measurable.aemeasurable
  change ((poissonSwitchBrownianPathLaw:Measure C(unitInterval, ℝ)).map unitIntervalEndpointBridge) =
    (poissonSwitchGaussianLimitLaw:Measure ℝ).prod (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  rw [← poissonSwitchBrownianPathLaw_eval_one]
  exact hI

theorem tendsto_poissonSwitchEndpointBridgeLaw :
    Tendsto (fun n ↦ (poissonInterpolatedCenteredSwitchPathLaw n).map unitIntervalEndpointBridge)
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.prod poissonSwitchBrownianBridgePathLaw)) := by
  rw [← poissonSwitchBrownianPathLaw_map_endpointBridge]
  exact (ProbabilityMeasure.continuous_map continuous_unitIntervalEndpointBridge).continuousAt.tendsto.comp
    tendsto_poissonInterpolatedCenteredSwitchPathLaw

end NHBandPoisson.PlanarPoissonSample
