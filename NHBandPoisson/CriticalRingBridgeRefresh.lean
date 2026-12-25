module

public import NHBandPoisson.GaussianCoordinateRefresh
public import NHBandPoisson.QuadraticRingBrownianBridgeScaling
public import NHBandPoisson.PoissonSwitchBridgeWeightedCovariance
public import NHBandPoisson.PoissonSwitchBrownianUpperMaximum

/-! Resample the bridge height at a short lag. The new path has the
same law and its difference from the old path is bounded by the height
change, uniformly over the whole interval. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

open PlanarPoissonSample

local notation "Q" => quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one

theorem isGaussian_criticalRingReferenceBridge :
    IsGaussian (Q : Measure C(unitInterval, ℝ)) := by
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge le_rfl zero_lt_one]
  let D : C(unitInterval, ℝ) →L[ℝ] C(unitInterval, ℝ) :=
    quadraticRingBridgeScale 0 • ContinuousLinearMap.id ℝ _
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let _ : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  change IsGaussian (μ.map D)
  infer_instance

theorem ae_criticalRingReferenceBridge_at_zero :
    ∀ᵐ f ∂(Q : Measure C(unitInterval, ℝ)), f 0 = 0 := by
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge le_rfl zero_lt_one]
  let S (f : C(unitInterval, ℝ)) := quadraticRingBridgeScale 0 • f
  have hS : Continuous S := (continuous_id : Continuous (id : C(unitInterval, ℝ) → C(unitInterval, ℝ))).const_smul
    (quadraticRingBridgeScale 0)
  rw [ProbabilityMeasure.toMeasure_map,
    ae_map_iff hS.measurable.aemeasurable (measurableSet_eq_fun (continuous_eval_const _).measurable measurable_const)]
  unfold poissonSwitchBrownianBridgePathLaw
  let F (f : C(unitInterval, ℝ)) := S f 0
  have hF : Continuous F := (continuous_eval_const (0:unitInterval)).comp hS
  change ∀ᵐ f ∂(poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ)).map unitIntervalBridge, F f = 0
  rw [ae_map_iff continuous_unitIntervalBridge.measurable.aemeasurable
      (measurableSet_eq_fun hF.measurable measurable_const)]
  filter_upwards [ae_poissonSwitchBrownianPathLaw_eval_zero] with f hf
  change quadraticRingBridgeScale 0*unitIntervalBridge f 0 = 0
  rw [unitIntervalBridge_zero,hf,mul_zero]

theorem integral_criticalRingReferenceBridge_eval_zero (t : unitInterval) :
    (∫ f : C(unitInterval, ℝ), f t ∂(Q : Measure C(unitInterval, ℝ))) = 0 := by
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge le_rfl zero_lt_one]
  let S (f : C(unitInterval, ℝ)) := quadraticRingBridgeScale 0 • f
  have hS : Continuous S := (continuous_id : Continuous (id : C(unitInterval, ℝ) → C(unitInterval, ℝ))).const_smul
    (quadraticRingBridgeScale 0)
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map hS.measurable.aemeasurable (continuous_eval_const t).measurable.aestronglyMeasurable]
  change (∫ f, quadraticRingBridgeScale 0*f t ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) = 0
  rw [integral_const_mul,show (∫ f, f t ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) = 0
    from integral_bridge_continuousLinearMap_zero (ContinuousMap.evalCLM ℝ t),mul_zero]

theorem integral_criticalRingReferenceBridge_eval_mul_eval (s t : unitInterval) :
    (∫ f : C(unitInterval, ℝ), f s*f t ∂(Q : Measure C(unitInterval, ℝ))) =
      (3/2)*unitIntervalBridgeCovarianceKernel (s:ℝ) (t:ℝ) := by
  rw [quadraticRingBrownianBridgePathLaw_eq_scaled_switchBridge le_rfl zero_lt_one]
  let S (f : C(unitInterval, ℝ)) := quadraticRingBridgeScale 0 • f
  have hS : Continuous S := (continuous_id : Continuous (id : C(unitInterval, ℝ) → C(unitInterval, ℝ))).const_smul
    (quadraticRingBridgeScale 0)
  have hF : Continuous (fun f : C(unitInterval, ℝ) ↦ f s*f t) :=
    (continuous_eval_const s).mul (continuous_eval_const t)
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map hS.measurable.aemeasurable hF.measurable.aestronglyMeasurable]
  change (∫ f, (quadraticRingBridgeScale 0*f s)*(quadraticRingBridgeScale 0*f t)
    ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) = _
  have h (x y : ℝ) : (quadraticRingBridgeScale 0*x)*(quadraticRingBridgeScale 0*y) =
      (quadraticRingBridgeScale 0)^2*(x*y) := by ring
  simp_rw [h,integral_const_mul,integral_eval_mul_eval_poissonSwitchBrownianBridgePathLaw]
  rw [← mul_assoc,sq_quadraticRingBridgeScale_mul_varianceRate zero_lt_one]
  norm_num

theorem variance_criticalRingReferenceBridge_eval (t : unitInterval) :
    variance (fun f : C(unitInterval, ℝ) ↦ f t) (Q : Measure C(unitInterval, ℝ)) =
      (3/2)*(t:ℝ)*(1-(t:ℝ)) := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let _ : IsGaussian μ := isGaussian_criticalRingReferenceBridge
  let E : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  have hM : MemLp (fun f : C(unitInterval, ℝ) ↦ f t) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun E).memLp_two
  rw [← covariance_self (continuous_eval_const t).measurable.aemeasurable,covariance_eq_sub hM hM,
    integral_criticalRingReferenceBridge_eval_zero t,mul_zero,sub_zero]
  change (∫ f, f t*f t ∂μ) = _
  rw [integral_criticalRingReferenceBridge_eval_mul_eval t t]
  simp only [unitIntervalBridgeCovarianceKernel,min_self]
  ring

def criticalRingBridgeRegressionDirection (h : unitInterval) : C(unitInterval, ℝ) :=
  gaussianCoordinateRegressionDirection (Q : Measure C(unitInterval, ℝ)) (ContinuousMap.evalCLM ℝ h)

theorem criticalRingBridgeRegressionDirection_apply (h t : unitInterval) :
    criticalRingBridgeRegressionDirection h t =
      ((3/2)*unitIntervalBridgeCovarianceKernel (h:ℝ) (t:ℝ))/
        ((3/2)*(h:ℝ)*(1-(h:ℝ))) := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let _ : IsGaussian μ := isGaussian_criticalRingReferenceBridge
  change ContinuousMap.evalCLM ℝ t (gaussianCoordinateRegressionDirection μ (ContinuousMap.evalCLM ℝ h)) = _
  rw [map_gaussianCoordinateRegressionDirection]
  change (∫ f, f h*f t ∂μ)/variance (fun f ↦ f h) μ = _
  rw [integral_criticalRingReferenceBridge_eval_mul_eval,variance_criticalRingReferenceBridge_eval]

theorem norm_criticalRingBridgeRegressionDirection_le_one (h : unitInterval) :
    ‖criticalRingBridgeRegressionDirection h‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro t
  rw [criticalRingBridgeRegressionDirection_apply]
  have h₀ : 0 ≤ (h:ℝ) := h.2.1
  have h₁ : (h:ℝ) ≤ 1 := h.2.2
  have ht₀ : 0 ≤ (t:ℝ) := t.2.1
  have ht₁ : (t:ℝ) ≤ 1 := t.2.2
  have hv : 0 ≤ (3/2)*(h:ℝ)*(1-(h:ℝ)) := by positivity [sub_nonneg.mpr h₁]
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg hv]
  apply div_le_of_le_mul₀ hv zero_le_one
  rw [one_mul]
  unfold unitIntervalBridgeCovarianceKernel
  rcases le_total (h:ℝ) (t:ℝ) with hht | hth
  · rw [min_eq_left hht,abs_of_nonneg (by nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr ht₁)])]
    nlinarith only [mul_nonneg h₀ (sub_nonneg.mpr hht)]
  · rw [min_eq_right hth,abs_of_nonneg (by nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr h₁)])]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hth) (sub_nonneg.mpr h₁)]

def criticalRingBridgeLocalScale (h : unitInterval) : ℝ :=
  Real.sqrt ((3/2)*(1-(h:ℝ)))

def criticalRingBridgeRefresh (h : unitInterval) (p : C(unitInterval, ℝ) × ℝ) : C(unitInterval, ℝ) :=
  p.1 + (Real.sqrt (h:ℝ)*criticalRingBridgeLocalScale h*p.2-p.1 h) • criticalRingBridgeRegressionDirection h

theorem continuous_criticalRingBridgeRefresh (h : unitInterval) :
    Continuous (criticalRingBridgeRefresh h) :=
  continuous_fst.add
    (((continuous_snd.const_mul _).sub ((continuous_eval_const h).comp continuous_fst)).smul continuous_const)

theorem map_criticalRingBridgeRefresh {h : unitInterval} (h₀ : 0 < (h:ℝ)) (h₁ : (h:ℝ) < 1) :
    ((Q : Measure C(unitInterval, ℝ)).prod (gaussianReal 0 1)).map (criticalRingBridgeRefresh h) =
      (Q : Measure C(unitInterval, ℝ)) := by
  let μ : Measure C(unitInterval, ℝ) := Q
  let _ : IsGaussian μ := isGaussian_criticalRingReferenceBridge
  let E : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ h
  let σ := Real.sqrt (h:ℝ)*criticalRingBridgeLocalScale h
  have hE : HasGaussianLaw (fun f ↦ E f) μ := (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun E
  have hM : (∫ f, E f ∂μ) = 0 := integral_criticalRingReferenceBridge_eval_zero h
  have hVar : variance (fun f ↦ E f) μ = σ^2 := by
    rw [show variance (fun f ↦ E f) μ = (3/2)*(h:ℝ)*(1-(h:ℝ))
      from variance_criticalRingReferenceBridge_eval h]
    unfold σ criticalRingBridgeLocalScale
    rw [mul_pow,Real.sq_sqrt h₀.le,Real.sq_sqrt (by positivity [sub_pos.mpr h₁])]
    ring
  have hV : 0 < variance (fun f ↦ E f) μ := by
    rw [hVar]
    unfold σ criticalRingBridgeLocalScale
    positivity [sub_pos.mpr h₁]
  have hMap : (gaussianReal 0 1).map (fun z ↦ σ*z) = μ.map E := by
    change _ = μ.map (fun f ↦ E f)
    rw [hE.map_eq_gaussianReal,hM,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    apply Subtype.ext
    change σ^2 = ((variance (fun f ↦ E f) μ).toNNReal:ℝ)
    rw [Real.coe_toNNReal _ hV.le,hVar]
  have hRefresh := map_gaussianCoordinateRefresh μ E hM hV (gaussianReal 0 1) (measurable_const.mul measurable_id) hMap
  refine (congrArg (fun f ↦ (μ.prod (gaussianReal 0 1)).map f) ?_).trans hRefresh
  funext p
  change p.1+(σ*p.2-p.1 h) • criticalRingBridgeRegressionDirection h =
    gaussianScalarCoordinateResidual μ E p.1 + (σ*p.2) • criticalRingBridgeRegressionDirection h
  rw [gaussianScalarCoordinateResidual_apply,sub_smul]
  change p.1+((σ*p.2) • criticalRingBridgeRegressionDirection h-p.1 h • criticalRingBridgeRegressionDirection h) =
    p.1-p.1 h • criticalRingBridgeRegressionDirection h+(σ*p.2) • criticalRingBridgeRegressionDirection h
  abel

theorem criticalRingBridgeRefresh_eval_zero (h : unitInterval) (p : C(unitInterval, ℝ) × ℝ) :
    criticalRingBridgeRefresh h p 0 = p.1 0 := by
  have hZ : criticalRingBridgeRegressionDirection h 0 = 0 := by
    rw [criticalRingBridgeRegressionDirection_apply]
    change ((3/2)*unitIntervalBridgeCovarianceKernel (h:ℝ) 0)/_ = 0
    simp [unitIntervalBridgeCovarianceKernel,min_eq_right h.2.1]
  unfold criticalRingBridgeRefresh
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,hZ,mul_zero,add_zero]

theorem criticalRingBridgeRefresh_eval_at_lag {h : unitInterval} (h₀ : 0 < (h:ℝ))
    (h₁ : (h:ℝ) < 1) (p : C(unitInterval, ℝ) × ℝ) :
    criticalRingBridgeRefresh h p h = Real.sqrt (h:ℝ)*criticalRingBridgeLocalScale h*p.2 := by
  have hOne : criticalRingBridgeRegressionDirection h h = 1 := by
    rw [criticalRingBridgeRegressionDirection_apply]
    unfold unitIntervalBridgeCovarianceKernel
    rw [min_self,show (3/2)*((h:ℝ)-(h:ℝ)*(h:ℝ)) = (3/2)*(h:ℝ)*(1-(h:ℝ)) by ring,
      div_self (by positivity [sub_pos.mpr h₁])]
  unfold criticalRingBridgeRefresh
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul,hOne,mul_one]
  ring

end NHBandPoisson
