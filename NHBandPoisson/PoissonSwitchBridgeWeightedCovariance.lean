module

public import NHBandPoisson.PoissonSwitchBridgeGaussianPath
public import NHBandPoisson.PoissonSwitchBridgeMidpoint
public import NHBandPoisson.UnitIntervalWeightedPathIntegral
public import NHBandPoisson.UnitIntervalBridgeCovarianceIntegral
public import Mathlib.MeasureTheory.Integral.Prod

/-! Covariances of continuous weighted path integrals are the
corresponding integrals against the bridge covariance kernel. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

theorem covariance_poissonSwitchBrownianBridge_at (s t : unitInterval) :
    cov[fun f : C(unitInterval, ℝ) ↦ f s,fun f ↦ f t;(poissonSwitchBrownianBridgePathLaw:Measure _)] =
      poissonSwitchVarianceRate*unitIntervalBridgeCovarianceKernel (s:ℝ) (t:ℝ) := by
  have h (s t : unitInterval) (hst : s ≤ t) :
      cov[fun f : C(unitInterval, ℝ) ↦ f s,fun f ↦ f t;(poissonSwitchBrownianBridgePathLaw:Measure _)] =
        poissonSwitchVarianceRate*unitIntervalBridgeCovarianceKernel (s:ℝ) (t:ℝ) := by
    let T : Fin 4 → unitInterval := ![0,s,t,1]
    have hT : Monotone T := Fin.monotone_iff_le_succ.mpr (fun i : Fin 3 ↦ by
      fin_cases i
      · exact s.2.1
      · exact hst
      · exact t.2.2)
    exact covariance_poissonSwitchBrownianBridgeEval T hT (by rfl) (by rfl) 1 2
  rcases le_total s t with hst | hts
  · exact h s t hst
  · rw [covariance_comm,h t s hts]
    simp only [unitIntervalBridgeCovarianceKernel,min_comm (t:ℝ),mul_comm (t:ℝ)]

theorem integral_eval_mul_eval_poissonSwitchBrownianBridgePathLaw (s t : unitInterval) :
    (∫ f : C(unitInterval, ℝ), f s*f t ∂(poissonSwitchBrownianBridgePathLaw:Measure _)) =
      poissonSwitchVarianceRate*unitIntervalBridgeCovarianceKernel (s:ℝ) (t:ℝ) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  have hΩ : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  let X (u : unitInterval) (f : C(unitInterval, ℝ)) := f u
  have hX (u : unitInterval) : HasGaussianLaw (X u) μ :=
    (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun (ContinuousMap.evalCLM ℝ u)
  have hM (u : unitInterval) : (∫ f, X u f ∂μ) = 0 :=
    integral_bridge_continuousLinearMap_zero (ContinuousMap.evalCLM ℝ u)
  have h := covariance_poissonSwitchBrownianBridge_at s t
  change covariance (X s) (X t) μ = _ at h
  rw [covariance_eq_sub (hX s).memLp_two (hX t).memLp_two,hM,hM,mul_zero,sub_zero] at h
  exact h

set_option maxHeartbeats 14000000 in
theorem covariance_poissonSwitchBrownianBridge_weighted_integrals (w v : C(unitInterval, ℝ)) :
    let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
    let ν := unitIntervalUniformReal
    let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
    cov[unitIntervalWeightedPathIntegralCLM w,unitIntervalWeightedPathIntegralCLM v;μ] =
      poissonSwitchVarianceRate*(∫ x : ℝ × ℝ,
        unitIntervalBridgeCovarianceKernel (P x.1:ℝ) (P x.2:ℝ)*w (P x.1)*v (P x.2) ∂ν.prod ν) := by
  intro μ ν P
  let L := unitIntervalWeightedPathIntegralCLM w
  let M := unitIntervalWeightedPathIntegralCLM v
  let S (x : C(unitInterval, ℝ) × (ℝ × ℝ)) :=
    (x.1 (P x.2.1)*w (P x.2.1))*(x.1 (P x.2.2)*v (P x.2.2))
  let B (f : C(unitInterval, ℝ)) := (‖w‖*‖v‖)*‖f‖^2
  have hP : Continuous P := continuous_projIcc
  have hS : Continuous S := by
    have h₁ := hP.comp (continuous_fst.comp
      (continuous_snd : Continuous (Prod.snd : C(unitInterval, ℝ) × (ℝ × ℝ) → ℝ × ℝ)))
    have h₂ := hP.comp (continuous_snd.comp
      (continuous_snd : Continuous (Prod.snd : C(unitInterval, ℝ) × (ℝ × ℝ) → ℝ × ℝ)))
    exact ((continuous_fst.eval h₁).mul (w.continuous.comp h₁)).mul
      ((continuous_fst.eval h₂).mul (v.continuous.comp h₂))
  have hB : Integrable B μ := integrable_norm_sq_poissonSwitchBrownianBridgePathLaw.const_mul _
  have hI : Integrable S (μ.prod (ν.prod ν)) := by
    have hMap : (μ.prod (ν.prod ν)).map Prod.fst = μ := by
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    have hBound : Integrable (fun x : C(unitInterval, ℝ) × (ℝ × ℝ) ↦ B x.1) (μ.prod (ν.prod ν)) :=
      (hMap.symm ▸ hB).comp_measurable measurable_fst
    refine hBound.mono' hS.measurable.aestronglyMeasurable ?_
    filter_upwards with x
    rcases x with ⟨f,s,t⟩
    change ‖(f (P s)*w (P s))*(f (P t)*v (P t))‖ ≤ B f
    rw [norm_mul,norm_mul,norm_mul]
    calc
      _ ≤ (‖f‖*‖w‖)*(‖f‖*‖v‖) := mul_le_mul
        (mul_le_mul (f.norm_coe_le_norm _) (w.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
        (mul_le_mul (f.norm_coe_le_norm _) (v.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by unfold B; ring
  have hG : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  have hL : HasGaussianLaw (fun f ↦ L f) μ := (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun L
  have hM : HasGaussianLaw (fun f ↦ M f) μ := (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun M
  have hL₀ : (∫ f, L f ∂μ) = 0 := integral_bridge_continuousLinearMap_zero L
  have hM₀ : (∫ f, M f ∂μ) = 0 := integral_bridge_continuousLinearMap_zero M
  change cov[fun f ↦ L f,fun f ↦ M f;μ] = _
  rw [covariance_eq_sub hL.memLp_two hM.memLp_two,hL₀,hM₀,mul_zero,sub_zero]
  have he (f : C(unitInterval, ℝ)) : L f*M f = ∫ x, S (f,x) ∂ν.prod ν :=
    (integral_prod_mul (μ:=ν) (ν:=ν) (fun s ↦ f (P s)*w (P s)) (fun t ↦ f (P t)*v (P t))).symm
  simp_rw [Pi.mul_apply,he]
  rw [← integral_prod _ hI,integral_prod_symm _ hI,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have hE (f : C(unitInterval, ℝ)) :
      S (f,x) = (w (P x.1)*v (P x.2))*(f (P x.1)*f (P x.2)) := by unfold S; ring
  simp_rw [hE]
  rw [integral_const_mul,integral_eval_mul_eval_poissonSwitchBrownianBridgePathLaw]
  ring

end NHBandPoisson.PlanarPoissonSample
