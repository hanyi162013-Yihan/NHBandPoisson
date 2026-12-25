module

public import NHBandPoisson.CrossoverCyclicBridgeCovariance
public import NHBandPoisson.CriticalRingCircleBrownianZoom
public import NHBandPoisson.CircleMassCovarianceFourierSeries
public import NHBandPoisson.CrossoverCholeskyDiagonalBridgeProjection

/-! The continuous Brownian bridge is invariant when the circle is
rotated and the value at the new origin is subtracted. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson

local notation "P" => C(unitInterval,ℝ)
local notation "CPath" => C(UnitAddCircle,ℝ)

def ringPeriodicPathCLM : P→L[ℝ]CPath where
  toFun := ringPeriodicPath
  map_add' f g := by
    ext u
    let v := AddCircle.equivIco (1:ℝ) 0 u
    have hv : (v:ℝ) ∈ Ico 0 1 := by simpa only [zero_add] using v.property
    have hu : ((v:ℝ):UnitAddCircle)=u := AddCircle.coe_equivIco
    change ringPeriodicPathEval (f+g) u = ringPeriodicPathEval f u+ringPeriodicPathEval g u
    rw [← hu,ringPeriodicPathEval_coe hv,ringPeriodicPathEval_coe hv,ringPeriodicPathEval_coe hv]
    simp only [ContinuousMap.add_apply]
    ring
  map_smul' a f := by
    ext u
    let v := AddCircle.equivIco (1:ℝ) 0 u
    have hv : (v:ℝ) ∈ Ico 0 1 := by simpa only [zero_add] using v.property
    have hu : ((v:ℝ):UnitAddCircle)=u := AddCircle.coe_equivIco
    change ringPeriodicPathEval (a • f) u = a*ringPeriodicPathEval f u
    rw [← hu,ringPeriodicPathEval_coe hv,ringPeriodicPathEval_coe hv]
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    ring
  cont := continuous_ringPeriodicPath

def crossoverReanchorBridge (r : unitInterval) : P→L[ℝ]P :=
  ((ContinuousMap.compCLM ℝ ℝ (unitIntervalCircleArc ((r:ℝ):UnitAddCircle) 1)) -
    (ContinuousLinearMap.const ℝ unitInterval).comp
      (ContinuousMap.evalCLM ℝ ((r:ℝ):UnitAddCircle))).comp ringPeriodicPathCLM

def crossoverBridgeWrappedTime (r : unitInterval) (hr : (r:ℝ)<1) (t : unitInterval) :
    unitInterval :=
  ⟨crossoverBrownianCyclicWrap r t,by
    unfold crossoverBrownianCyclicWrap
    have h₀ := r.property.1
    have h₁ := t.property.1
    have h₂ := t.property.2
    split <;> constructor <;> linarith⟩

private theorem crossoverBridgeWrappedTime_circle (r : unitInterval) (hr : (r:ℝ)<1)
    (t : unitInterval) :
    ((crossoverBridgeWrappedTime r hr t:ℝ):UnitAddCircle) =
      ((r:ℝ):UnitAddCircle)+((t:ℝ):UnitAddCircle) := by
  change ((crossoverBrownianCyclicWrap r t:ℝ):UnitAddCircle) = _
  unfold crossoverBrownianCyclicWrap
  split
  · rw [AddCircle.coe_add]
  · rw [AddCircle.coe_sub,AddCircle.coe_period,sub_zero,AddCircle.coe_add]

theorem crossoverReanchorBridge_apply (r : unitInterval) (hr : (r:ℝ)<1)
    (f : P) (hf : f 1=f 0) (t : unitInterval) :
    crossoverReanchorBridge r f t = f (crossoverBridgeWrappedTime r hr t)-f r := by
  change ringPeriodicPath f (((r:ℝ):UnitAddCircle)+((1*(t:ℝ):ℝ):UnitAddCircle)) -
    ringPeriodicPath f ((r:ℝ):UnitAddCircle) = _
  rw [one_mul,← crossoverBridgeWrappedTime_circle r hr t,
    ringPeriodicPath_apply_coe_of_loop f hf,ringPeriodicPath_apply_coe_of_loop f hf]

private theorem covariance_eq_of_ae {μ : Measure P} {f f' g g' : P→ℝ}
    (hf : f=ᵐ[μ] f') (hg : g=ᵐ[μ] g') :
    covariance f g μ=covariance f' g' μ := by
  unfold covariance
  rw [integral_congr_ae hf,integral_congr_ae hg]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  rw [hx,hy]

theorem map_crossoverBrownianBridgePathLaw_reanchor {T : ℝ} (hT : 0≤T)
    (r : unitInterval) (hr : (r:ℝ)<1) :
    (crossoverBrownianBridgePathLaw T).map (crossoverReanchorBridge r) =
        crossoverBrownianBridgePathLaw T := by
  let μ := crossoverBrownianBridgePathLaw T
  let L := crossoverReanchorBridge r
  let w := crossoverBridgeWrappedTime r hr
  let : IsGaussian (μ:Measure P) := isGaussian_crossoverBrownianBridgePathLaw T
  let : IsGaussian (μ.map L:Measure P) := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact ((IsGaussian.hasGaussianLaw_id (μ:=(μ:Measure P))).map L).isGaussian_map
  have hEval (s : unitInterval) : (fun f : P ↦ L f s) =ᵐ[(μ:Measure P)]
      fun f ↦ f (w s)-f r := by
    filter_upwards [ae_crossoverBrownianBridgePathLaw_periodic T] with f hf
    exact crossoverReanchorBridge_apply r hr f hf s
  have hLp (s : unitInterval) : MemLp (fun f : P ↦ f s) 2 (μ:Measure P) :=
    (IsGaussian.memLp_two_id (μ:=(μ:Measure P))).continuousLinearMap_comp
      (ContinuousMap.evalCLM ℝ s)
  apply probabilityMeasure_unitInterval_gaussian_eq_of_covariances (μ.map L) μ
  · intro s
    rw [ProbabilityMeasure.toMeasure_map,integral_map L.continuous.measurable.aemeasurable
      (continuous_eval_const s).aestronglyMeasurable,integral_congr_ae (hEval s),
      integral_sub ((hLp (w s)).integrable (by norm_num)) ((hLp r).integrable (by norm_num)),
      integral_crossoverBrownianBridge_eval hT,integral_crossoverBrownianBridge_eval hT,sub_self]
  · exact integral_crossoverBrownianBridge_eval hT
  · intro s t
    rw [ProbabilityMeasure.toMeasure_map,covariance_map_fun (continuous_eval_const s).aestronglyMeasurable
      (continuous_eval_const t).aestronglyMeasurable L.continuous.measurable.aemeasurable]
    change covariance (fun f : P ↦ L f s) (fun f : P ↦ L f t) (μ:Measure P)=_
    rw [covariance_eq_of_ae (hEval s) (hEval t),
      covariance_fun_sub_fun_sub (hLp (w s)) (hLp r) (hLp (w t)) (hLp r)]
    simp only [μ,covariance_crossoverBrownianBridge_eval hT]
    have h := unitIntervalBridgeCovarianceKernel_reanchored r s t hr s.property t.property
    change unitIntervalBridgeCovarianceKernel (w s) (w t) -
      unitIntervalBridgeCovarianceKernel (w s) r -
      unitIntervalBridgeCovarianceKernel r (w t) + unitIntervalBridgeCovarianceKernel r r = _ at h
    linear_combination T*h

end NHBandPoisson
