module

public import NHBandPoisson.QuadraticOpenBulkDiffusionLimit
public import NHBandPoisson.QuadraticRingBrownianBridgeScaling
public import NHBandPoisson.PoissonSwitchBridgeEndpoint

/-! The bridge-plus-endpoint limit is Brownian motion with diffusion
coefficient three divided by twice the bulk gap. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem quadraticOpenBulkBrownianPathLaw_eq_scaled_switchBrownian {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) :
    quadraticOpenBulkBrownianPathLaw q hq hq' =
      poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f) := by
  let c := quadraticRingBridgeScale q
  let A (f : C(unitInterval, ℝ)) := c • f
  let B (s : ℝ) := c * s
  let E (f : C(unitInterval, ℝ)) := f 1
  let J (f : C(unitInterval, ℝ)) := (unitIntervalBridge f, E f)
  let μ : Measure C(unitInterval, ℝ) := poissonSwitchBrownianPathLaw
  let Q : Measure C(unitInterval, ℝ) := poissonSwitchBrownianBridgePathLaw
  let N : Measure ℝ := poissonSwitchGaussianLimitLaw
  let : IsProbabilityMeasure N := by unfold N; infer_instance
  have hA : Measurable A := (continuous_id.const_smul c).measurable
  have hB : Measurable B := measurable_id.const_mul _
  have hE : Measurable E := (continuous_eval_const (1 : unitInterval)).measurable
  have hJ : Measurable J := continuous_unitIntervalBridge.measurable.prodMk hE
  have hAB : Measurable (Prod.map A B : C(unitInterval, ℝ) × ℝ → C(unitInterval, ℝ) × ℝ) :=
    (hA.comp measurable_fst).prodMk (hB.comp measurable_snd)
  have hInd := (indepFun_poissonSwitchBrownianEndpoint_bridge.symm).map_prod_eq_prod_map_map
    continuous_unitIntervalBridge.measurable.aemeasurable hE.aemeasurable
  change μ.map J = Q.prod (μ.map E) at hInd
  have hEMap : μ.map E = N := congrArg ProbabilityMeasure.toMeasure poissonSwitchBrownianPathLaw_eval_one
  rw [hEMap] at hInd
  have hN : N.map B = (quadraticOpenBulkDiffusionEndpointLaw q : Measure ℝ) := by
    let v : ℝ≥0 := ⟨c ^ 2, sq_nonneg c⟩
    have hV : v * poissonSwitchVarianceRate.toNNReal = (3 / (2 * (1 - q)) : ℝ).toNNReal := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul]
      change c ^ 2 * (poissonSwitchVarianceRate.toNNReal : ℝ) = _
      have hp : 0 ≤ (3 / (2 * (1 - q)) : ℝ) := by positivity [sub_pos.mpr hq']
      rw [Real.coe_toNNReal _ poissonSwitchVarianceRate_pos.le, Real.coe_toNNReal _ hp]
      rw [sq_quadraticRingBridgeScale_mul_varianceRate hq']
      field_simp [(sub_pos.mpr hq').ne']
    change (gaussianReal 0 poissonSwitchVarianceRate.toNNReal).map (c * ·) = _
    rw [gaussianReal_map_const_mul, mul_zero]
    change gaussianReal 0 (v * poissonSwitchVarianceRate.toNNReal) = _
    rw [hV]
    rfl
  rw [quadraticOpenBulkBrownianPathLaw, quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge hq hq']
  apply ProbabilityMeasure.toMeasure_injective
  change ((Q.map A).prod (quadraticOpenBulkDiffusionEndpointLaw q : Measure ℝ)).map openBulkPathFromEndpoint =
    μ.map A
  rw [← hN, Measure.map_prod_map Q N hA hB, ← hInd,
    Measure.map_map hAB hJ, Measure.map_map continuous_openBulkPathFromEndpoint.measurable (hAB.comp hJ)]
  congr 1
  funext f
  ext t
  simp only [Function.comp_apply, Prod.map_apply, J, E, A, B, openBulkPathFromEndpoint,
    ContinuousMap.add_apply, ContinuousMap.smul_apply, unitIntervalBridge_apply, unitIntervalTime,
    ContinuousMap.coe_mk, smul_eq_mul]
  ring

/-- The subtracting of the exact linear drift gives a Brownian limit with
covariance coefficient three divided by twice the bulk gap. -/
theorem tendsto_quadraticOpenBulkDriftRemovedPathLaw_scaledBrownian {q : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (W : ℕ → ℝ) (hW : ∀ n, 0 < W n) :
    Tendsto (fun n ↦ quadraticOpenBulkDriftRemovedPathLaw q (W n) (k n)) atTop
      (𝓝 (poissonSwitchBrownianPathLaw.map (fun f ↦ quadraticRingBridgeScale q • f))) := by
  rw [← quadraticOpenBulkBrownianPathLaw_eq_scaled_switchBrownian hq hq']
  exact tendsto_quadraticOpenBulkDriftRemovedPathLaw hq hq' k hk W hW

end NHBandPoisson
