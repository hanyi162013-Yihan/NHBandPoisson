module

public import NHBandPoisson.PoissonSwitchBridgeMeanCovariance
public import NHBandPoisson.PoissonSwitchBridgeEnergyMean
public import NHBandPoisson.GaussianMixedFourthMoment

/-! The mixed moment between the squared bridge mean and its energy
follows from the two-coordinate Gaussian fourth moment. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson

theorem integral_sq_unitIntervalBridgeVarianceFactor :
    (∫ t, (t - t ^ 2 : ℝ) ^ 2 ∂unitIntervalUniformReal) = 1 / 30 := by
  have h := integral_sq_unitIntervalBridgeCovarianceKernel
  have hAE : (fun t ↦ ∫ s, unitIntervalBridgeCovarianceKernel s t ^ 2 ∂unitIntervalUniformReal)
      =ᵐ[unitIntervalUniformReal] fun t ↦ (t - t ^ 2) ^ 2 / 3 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with t ht
    rw [integral_sq_unitIntervalBridgeCovarianceKernel_slice ht]
    ring
  rw [integral_congr_ae hAE, integral_div] at h
  linarith only [h]

namespace PlanarPoissonSample

theorem variance_bridge_spatialMean :
    variance (fun f ↦ unitIntervalPathMean f) (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)) =
      poissonSwitchVarianceRate / 12 := by
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  have hM : MemLp (fun f ↦ unitIntervalPathMean f) 2 μ :=
    ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun unitIntervalPathMean).memLp_two
  have h₀ : (∫ f, unitIntervalPathMean f ∂μ) = 0 :=
    integral_bridge_continuousLinearMap_zero unitIntervalPathMean
  change variance (fun f ↦ unitIntervalPathMean f) μ = _
  rw [variance_eq_sub hM, h₀,
    zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
  exact integral_bridge_sq_mean

theorem integrable_and_integral_bridge_eval_sq_mul_spatialMean_sq (t : unitInterval) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let v := (t : ℝ) - (t : ℝ) ^ 2
    Integrable (fun f ↦ (f t) ^ 2 * (unitIntervalPathMean f) ^ 2) μ ∧
      (∫ f, (f t) ^ 2 * (unitIntervalPathMean f) ^ 2 ∂μ) =
        poissonSwitchVarianceRate ^ 2 * (v / 12 + v ^ 2 / 2) := by
  intro μ v
  let E : C(unitInterval, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ t
  let M := unitIntervalPathMean
  let : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  have hGauss : HasGaussianLaw (fun f ↦ (E f, M f)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun (E.prod M)
  have hELp : MemLp (fun f ↦ E f) 2 μ := ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun E).memLp_two
  have hMLp : MemLp (fun f ↦ M f) 2 μ := ((IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun M).memLp_two
  have hE₀ : (∫ f, E f ∂μ) = 0 := integral_bridge_continuousLinearMap_zero E
  have hM₀ : (∫ f, M f ∂μ) = 0 := integral_bridge_continuousLinearMap_zero M
  have hVarE : variance (fun f ↦ E f) μ = poissonSwitchVarianceRate * v := by
    rw [variance_eq_sub hELp, hE₀, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    exact (integrable_sq_eval_and_integral_poissonSwitchBrownianBridgePathLaw t).2
  have hCov : covariance (fun f ↦ E f) (fun f ↦ M f) μ = poissonSwitchVarianceRate * v / 2 := by
    rw [covariance_eq_sub hELp hMLp, hE₀, hM₀, zero_mul, sub_zero]
    refine (integral_bridge_eval_mul_mean t).trans ?_
    dsimp only [v]
    ring
  obtain ⟨hI, h⟩ := integrable_and_integral_sq_mul_sq_of_centered_gaussian_pair hGauss hE₀ hM₀
  refine ⟨hI, h.trans ?_⟩
  have hVarM : variance (fun f ↦ M f) μ = poissonSwitchVarianceRate / 12 := variance_bridge_spatialMean
  rw [hVarE, hVarM, hCov]
  ring

theorem integrable_and_integral_bridgeEnergy_mul_spatialMean_sq :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    Integrable (fun f ↦ unitIntervalPathEnergy f * (unitIntervalPathMean f) ^ 2) μ ∧
      (∫ f, unitIntervalPathEnergy f * (unitIntervalPathMean f) ^ 2 ∂μ) =
        poissonSwitchVarianceRate ^ 2 * (11 / 360) := by
  intro μ
  let ν := unitIntervalUniformReal
  let P := projIcc 0 1 (show (0 : ℝ) ≤ 1 from zero_le_one)
  let V (t : ℝ) := (P t : ℝ) - (P t : ℝ) ^ 2
  let M := unitIntervalPathMean
  let F (p : C(unitInterval, ℝ) × ℝ) := (p.1 (P p.2)) ^ 2 * (M p.1) ^ 2
  let σ := poissonSwitchVarianceRate
  have hP : Continuous P := continuous_projIcc
  have hV : Continuous V :=
    (continuous_subtype_val.comp hP).sub ((continuous_subtype_val.comp hP).pow 2)
  have hF : Continuous F :=
    ((continuous_fst.eval (hP.comp continuous_snd)).pow 2).mul ((M.continuous.comp continuous_fst).pow 2)
  have hRange (t : ℝ) : 0 ≤ V t ∧ V t ≤ 1 := by
    have ht0 := (P t).2.1
    have ht1 := (P t).2.2
    dsimp only [V]
    constructor
    · nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    · linarith only [ht1, sq_nonneg (P t : ℝ)]
  have hI : Integrable V ν := ⟨hV.measurable.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (hRange t).1]
      exact (hRange t).2)⟩
  have hI₂ : Integrable (fun t ↦ V t ^ 2) ν := ⟨(hV.pow 2).measurable.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa only [one_pow] using pow_le_pow_left₀ (hRange t).1 (hRange t).2 2)⟩
  have hMean (t : ℝ) : (∫ f, F (f, t) ∂μ) = σ ^ 2 * (V t / 12 + V t ^ 2 / 2) :=
    (integrable_and_integral_bridge_eval_sq_mul_spatialMean_sq (P t)).2
  have hProd : Integrable F (μ.prod ν) := by
    apply (integrable_prod_iff' hF.measurable.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun t ↦ (integrable_and_integral_bridge_eval_sq_mul_spatialMean_sq (P t)).1), ?_⟩
    have hNorm (f : C(unitInterval, ℝ)) (t : ℝ) : ‖F (f, t)‖ = F (f, t) :=
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    simp_rw [hNorm, hMean]
    exact ((hI.div_const _).add (hI₂.div_const _)).const_mul _
  have hEnergy (f : C(unitInterval, ℝ)) :
      (∫ t, F (f, t) ∂ν) = unitIntervalPathEnergy f * (M f) ^ 2 := by
    change (∫ t, (f (P t)) ^ 2 * (M f) ^ 2 ∂ν) = _
    rw [integral_mul_const]
    rfl
  have hVreal : V =ᵐ[ν] fun t ↦ t - t ^ 2 := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))]
      with t ht
    have he : (P t : ℝ) = t := by rw [show P t = ⟨t, ht⟩ from projIcc_of_mem _ ht]
    simp only [V, he]
  have hFirst : (∫ t, V t ∂ν) = 1 / 6 :=
    (integral_congr_ae hVreal).trans integral_unitIntervalBridgeVarianceFactor
  have hSecond : (∫ t, V t ^ 2 ∂ν) = 1 / 30 :=
    (integral_congr_ae (hVreal.mono fun _ h ↦ congrArg (fun x : ℝ ↦ x ^ 2) h)).trans
      integral_sq_unitIntervalBridgeVarianceFactor
  refine ⟨hProd.integral_prod_left.congr (ae_of_all _ hEnergy), ?_⟩
  calc
    _ = ∫ f, ∫ t, F (f, t) ∂ν ∂μ := integral_congr_ae (ae_of_all _ fun f ↦ (hEnergy f).symm)
    _ = ∫ t, ∫ f, F (f, t) ∂μ ∂ν := by rw [← integral_prod _ hProd, integral_prod_symm _ hProd]
    _ = _ := by
      simp_rw [hMean]
      rw [integral_const_mul, integral_add (hI.div_const _) (hI₂.div_const _),
        integral_div, integral_div, hFirst, hSecond]
      ring

end PlanarPoissonSample

end NHBandPoisson

