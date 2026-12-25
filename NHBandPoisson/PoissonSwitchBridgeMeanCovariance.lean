module

public import NHBandPoisson.PoissonSwitchBridgeWeightedCovariance
public import NHBandPoisson.UnitIntervalBridgeCovarianceMean
public import NHBandPoisson.RingBlockMassFluctuation

/-! Subtracting the spatial mean makes the bridge covariance a
function of the circular separation. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 6200000 in
theorem integral_bridge_linear_mul_mean (L : C(unitInterval, ℝ) →L[ℝ] ℝ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    (∫ f, L f*unitIntervalPathMean f ∂μ) =
      ∫ t, ∫ f, L f*f (projIcc 0 1 zero_le_one t) ∂μ ∂unitIntervalUniformReal := by
  intro μ
  let ν := unitIntervalUniformReal
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 by norm_num)
  let F (x : C(unitInterval, ℝ) × ℝ) := L x.1*x.1 (P x.2)
  let B (f : C(unitInterval, ℝ)) := ‖L‖*‖f‖^2
  have hC : Continuous F :=
    (L.continuous.comp continuous_fst).mul (continuous_fst.eval (continuous_projIcc.comp continuous_snd))
  have hB : Integrable B μ := integrable_norm_sq_poissonSwitchBrownianBridgePathLaw.const_mul _
  have hMap : (μ.prod ν).map Prod.fst = μ := by
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hI : Integrable F (μ.prod ν) := by
    refine ((hMap.symm ▸ hB).comp_measurable measurable_fst).mono'
      hC.measurable.aestronglyMeasurable ?_
    filter_upwards with x
    change ‖L x.1*x.1 (P x.2)‖ ≤ B x.1
    rw [norm_mul]
    exact (mul_le_mul (L.le_opNorm _) (x.1.norm_coe_le_norm _) (norm_nonneg _) (by positivity)).trans_eq
      (by unfold B; ring)
  have hInner (f : C(unitInterval, ℝ)) : L f*unitIntervalPathMean f = ∫ t, F (f,t) ∂ν := by
    rw [unitIntervalPathMean_eq_integral,← integral_const_mul]
  simp_rw [hInner]
  rw [← integral_prod F hI,integral_prod_symm F hI]

theorem integral_bridge_eval_mul_mean (s : unitInterval) :
    (∫ f : C(unitInterval, ℝ), f s*unitIntervalPathMean f ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
      poissonSwitchVarianceRate*((s:ℝ)*(1-(s:ℝ))/2) := by
  have h := integral_bridge_linear_mul_mean (ContinuousMap.evalCLM ℝ s)
  change (∫ f : C(unitInterval, ℝ), f s*unitIntervalPathMean f ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
    _ at h
  rw [h]
  simp_rw [ContinuousMap.evalCLM_apply,integral_eval_mul_eval_poissonSwitchBrownianBridgePathLaw]
  rw [integral_const_mul]
  congr 1
  have he : (fun t : ℝ ↦ unitIntervalBridgeCovarianceKernel (s:ℝ) (projIcc 0 1 zero_le_one t:ℝ))
      =ᵐ[unitIntervalUniformReal] fun t ↦ unitIntervalBridgeCovarianceKernel t (s:ℝ) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))]
      with t ht
    rw [projIcc_of_mem _ ht]
    dsimp only [unitIntervalBridgeCovarianceKernel]
    rw [min_comm (s:ℝ) t,mul_comm (s:ℝ) t]
  exact (integral_congr_ae he).trans (integral_unitIntervalBridgeCovarianceKernel_slice s.property)

theorem integral_bridge_sq_mean :
    (∫ f, (unitIntervalPathMean f)^2 ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
      poissonSwitchVarianceRate/12 := by
  simp only [pow_two]
  rw [integral_bridge_linear_mul_mean unitIntervalPathMean]
  simp_rw [mul_comm (unitIntervalPathMean _),integral_bridge_eval_mul_mean]
  rw [integral_const_mul]
  have hE : (fun t : ℝ ↦ (projIcc 0 1 zero_le_one t:ℝ)*(1-(projIcc 0 1 zero_le_one t:ℝ))/2)
      =ᵐ[unitIntervalUniformReal] fun t ↦ t*(1-t)/2 := by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))]
      with t ht
    rw [projIcc_of_mem _ ht]
  rw [integral_congr_ae hE,integral_half_unitIntervalVarianceFactor]
  ring

theorem covariance_poissonSwitchCenteredBridge_at (s t : unitInterval) :
    cov[fun f ↦ unitIntervalCenteredPath f s,fun f ↦ unitIntervalCenteredPath f t;
      (poissonSwitchBrownianBridgePathLaw:Measure _)] =
      poissonSwitchVarianceRate*(1/12-|((s:ℝ)-(t:ℝ))| * (1-|((s:ℝ)-(t:ℝ))|)/2) := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let X (u : unitInterval) (f : C(unitInterval, ℝ)) := f u
  let M := unitIntervalPathMean
  let _ : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  have hX (u : unitInterval) : MemLp (X u) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun (ContinuousMap.evalCLM ℝ u)).memLp_two
  have hM : MemLp (fun f ↦ M f) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun M).memLp_two
  have hXM (u : unitInterval) : cov[X u,fun f ↦ M f;μ] =
      poissonSwitchVarianceRate*((u:ℝ)*(1-(u:ℝ))/2) := by
    rw [covariance_eq_sub (hX u) hM,show (∫ f, X u f ∂μ) = 0 from
      integral_bridge_continuousLinearMap_zero (ContinuousMap.evalCLM ℝ u),zero_mul,sub_zero]
    exact integral_bridge_eval_mul_mean u
  have hMM : cov[fun f ↦ M f,fun f ↦ M f;μ] = poissonSwitchVarianceRate/12 := by
    rw [covariance_eq_sub hM hM,show (∫ f, M f ∂μ) = 0 from
      integral_bridge_continuousLinearMap_zero M,zero_mul,sub_zero]
    simpa only [pow_two,Pi.mul_apply,M,μ] using integral_bridge_sq_mean
  simp only [unitIntervalCenteredPath_apply]
  change cov[X s-(fun f ↦ M f),X t-(fun f ↦ M f);μ] = _
  rw [covariance_sub_sub (hX s) hM (hX t) hM,
    show cov[X s,X t;μ] = _ from covariance_poissonSwitchBrownianBridge_at s t,
    hXM,covariance_comm (fun f ↦ M f) (X t),hXM,hMM]
  unfold unitIntervalBridgeCovarianceKernel
  rcases le_total (s:ℝ) (t:ℝ) with h | h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]
    ring

end NHBandPoisson.PlanarPoissonSample
