module

public import NHBandPoisson.PoissonSwitchBridgeMeanCovariance
public import NHBandPoisson.QuadraticRingBrownianBridgeScaling
public import NHBandPoisson.RingBlockMassFluctuationLimit

/-! The centered ring bridge is Gaussian. Its covariance depends
only on the separation along the ring. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology

namespace NHBandPoisson

open PlanarPoissonSample

def quadraticRingCenteredBridgeLaw (q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) :
    ProbabilityMeasure C(unitInterval, ℝ) :=
  (quadraticRingBrownianBridgePathLaw q hq hq').map unitIntervalCenteredPath

theorem toMeasure_quadraticRingCenteredBridgeLaw_eq {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)) =
      (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        (quadraticRingBridgeScale q • unitIntervalCenteredPath) := by
  unfold quadraticRingCenteredBridgeLaw
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge hq hq']
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := quadraticRingBridgeScale q
  let T (f : C(unitInterval, ℝ)) := c • f
  have hT : Measurable T := (continuous_id.const_smul c).measurable
  change (μ.map T).map unitIntervalCenteredPath = μ.map (c • unitIntervalCenteredPath)
  rw [Measure.map_map unitIntervalCenteredPath.continuous.measurable hT]
  congr 1
  funext f
  exact unitIntervalCenteredPath.map_smul c f

theorem isGaussian_quadraticRingCenteredBridgeLaw {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) :
    IsGaussian (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)) := by
  rw [toMeasure_quadraticRingCenteredBridgeLaw_eq hq hq']
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let _ : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  exact ((IsGaussian.hasGaussianLaw_id (μ:=μ)).map
    (quadraticRingBridgeScale q • unitIntervalCenteredPath)).isGaussian_map

theorem covariance_quadraticRingCenteredBridge_at {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (s t : unitInterval) :
    let d := |(s:ℝ)-(t:ℝ)|
    cov[fun f : C(unitInterval, ℝ) ↦ f s,fun f ↦ f t;
      (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ))] =
      (1/12-d*(1-d)/2)/(2*(1-q)/3) := by
  intro d
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := quadraticRingBridgeScale q
  let T := c • unitIntervalCenteredPath
  have hE (u : unitInterval) : Continuous (fun f : C(unitInterval, ℝ) ↦ f u) := continuous_eval_const u
  have hMeas : Measurable T := T.continuous.measurable
  rw [toMeasure_quadraticRingCenteredBridgeLaw_eq hq hq',covariance_map_fun
    (hE s).measurable.aestronglyMeasurable (hE t).measurable.aestronglyMeasurable hMeas.aemeasurable]
  change cov[fun f ↦ c*unitIntervalCenteredPath f s,fun f ↦ c*unitIntervalCenteredPath f t;μ] = _
  rw [covariance_const_mul_left,covariance_const_mul_right,covariance_poissonSwitchCenteredBridge_at]
  change c*(c*(poissonSwitchVarianceRate*(1/12-d*(1-d)/2))) = _
  rw [show ∀ x : ℝ, c*(c*(poissonSwitchVarianceRate*x)) = (c^2*poissonSwitchVarianceRate)*x by
    intro x; ring,show c^2*poissonSwitchVarianceRate = 1/(2*(1-q)/3) from
      sq_quadraticRingBridgeScale_mul_varianceRate hq']
  ring

theorem quadraticRingCenteredBridgeLaw_map_eval {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (t : unitInterval) :
    (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      gaussianReal 0 (1/(8*(1-q)):ℝ).toNNReal := by
  let μ := (quadraticRingCenteredBridgeLaw q hq hq' : Measure C(unitInterval, ℝ))
  let P := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let _ : IsGaussian μ := isGaussian_quadraticRingCenteredBridgeLaw hq hq'
  let E : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  let T := quadraticRingBridgeScale q • unitIntervalCenteredPath
  have hE : HasGaussianLaw (fun f ↦ E f) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun E
  have hMean : (∫ f, E f ∂μ) = 0 := by
    change (∫ f, E f ∂(quadraticRingCenteredBridgeLaw q hq hq' : Measure _)) = 0
    rw [toMeasure_quadraticRingCenteredBridgeLaw_eq hq hq']
    change (∫ f, E f ∂P.map T) = 0
    rw [integral_map T.continuous.measurable.aemeasurable E.continuous.measurable.aestronglyMeasurable]
    exact integral_bridge_continuousLinearMap_zero (E.comp T)
  have hVar : variance (fun f ↦ E f) μ = 1/(8*(1-q)) := by
    have h := covariance_quadraticRingCenteredBridge_at hq hq' t t
    change cov[fun f ↦ E f,fun f ↦ E f;μ] = _ at h
    rw [covariance_self hE.aemeasurable,sub_self,abs_zero,zero_mul,zero_div,sub_zero] at h
    exact h.trans (by field_simp [(sub_pos.mpr hq').ne']; ring)
  change μ.map (fun f ↦ E f) = _
  rw [hE.map_eq_gaussianReal,hMean,hVar]

end NHBandPoisson
