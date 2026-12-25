module

public import NHBandPoisson.PoissonSwitchBridgeWeightedCovariance
public import NHBandPoisson.UnitIntervalBridgeSineModes
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The sine coordinates are independent centered Gaussian
random variables, with inverse-square variances. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson

namespace PlanarPoissonSample

set_option maxHeartbeats 16000000 in
theorem covariance_poissonSwitchBrownianBridge_sineCoordinates (m n : ℕ) :
    cov[unitIntervalSineCoordinate m,unitIntervalSineCoordinate n;(poissonSwitchBrownianBridgePathLaw:Measure _)] =
      if m = n then poissonSwitchVarianceRate/(unitIntervalSineFrequency n)^2 else 0 := by
  let ν := unitIntervalUniformReal
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  let p (t : ℝ) := (P t:ℝ)
  let F := unitIntervalSineFrequency n
  let w := unitIntervalNormalizedSineMode m
  let v := unitIntervalNormalizedSineMode n
  let K := unitIntervalBridgeCovarianceKernel
  let H (x : ℝ × ℝ) := K (p x.1) (p x.2)*w (P x.1)*v (P x.2)
  have hC : Continuous P := continuous_projIcc
  have hp : Continuous p := continuous_subtype_val.comp hC
  have hH : Continuous H :=
    ((continuous_unitIntervalBridgeCovarianceKernel.comp ((hp.comp continuous_fst).prodMk (hp.comp continuous_snd))).mul
      (w.continuous.comp (hC.comp continuous_fst))).mul (v.continuous.comp (hC.comp continuous_snd))
  have hK (s t : ℝ) : |K (p s) (p t)| ≤ 2 := by
    have h₁ : |min (p s) (p t)| ≤ 1 := by
      rw [abs_of_nonneg (le_min (P s).2.1 (P t).2.1)]
      exact (min_le_left _ _).trans (P s).2.2
    have h₂ : |p s*p t| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg (P s).2.1 (P t).2.1)]
      exact (mul_le_of_le_one_right (P s).2.1 (P t).2.2).trans (P s).2.2
    exact (abs_sub _ _).trans (by linarith)
  have hI : Integrable H (ν.prod ν) := by
    refine ⟨hH.measurable.aestronglyMeasurable,HasFiniteIntegral.of_bounded (C:=2*‖w‖*‖v‖) ?_⟩
    filter_upwards with x
    change ‖K (p x.1) (p x.2)*w (P x.1)*v (P x.2)‖ ≤ _
    rw [norm_mul,norm_mul]
    apply mul_le_mul _ (v.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs (K (p x.1) (p x.2))]
    exact mul_le_mul (hK _ _) (w.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  have hS : ∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hpEq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : p t = t := by
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hInner : (fun s ↦ ∫ t, H (s,t) ∂ν) =ᵐ[ν]
      fun s ↦ (2/F^2)*(unitIntervalSineWave m s*unitIntervalSineWave n s) := by
    filter_upwards [hS] with s hs
    have hE : (fun t ↦ H (s,t)) =ᵐ[ν] fun t ↦
        (2*unitIntervalSineWave m s)*(K s t*unitIntervalSineWave n t) := by
      filter_upwards [hS] with t ht
      change K (p s) (p t)*(Real.sqrt 2*unitIntervalSineWave m (p s))*
        (Real.sqrt 2*unitIntervalSineWave n (p t)) = _
      rw [hpEq hs,hpEq ht]
      rw [show (K s t*(Real.sqrt 2*unitIntervalSineWave m s))*(Real.sqrt 2*unitIntervalSineWave n t) =
          (Real.sqrt 2)^2*unitIntervalSineWave m s*(K s t*unitIntervalSineWave n t) by ring,
        Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
    rw [integral_congr_ae hE,integral_const_mul,integral_unitIntervalBridgeCovarianceKernel_mul_sineWave n hs]
    dsimp [F]
    ring
  have hCov := covariance_poissonSwitchBrownianBridge_weighted_integrals w v
  change cov[unitIntervalSineCoordinate m,unitIntervalSineCoordinate n;(poissonSwitchBrownianBridgePathLaw:Measure _)] =
    poissonSwitchVarianceRate*(∫ x, H x ∂ν.prod ν) at hCov
  rw [hCov,integral_prod H hI,integral_congr_ae hInner,integral_const_mul,integral_unitIntervalSineWave_mul]
  by_cases h : m = n
  · rw [if_pos h,if_pos h]
    dsimp [F]
    ring
  · rw [if_neg h,if_neg h,mul_zero,mul_zero]

theorem poissonSwitchBrownianBridgePathLaw_map_sineCoordinate (n : ℕ) :
    (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).map (unitIntervalSineCoordinate n) =
      gaussianReal 0 (poissonSwitchVarianceRate/(unitIntervalSineFrequency n)^2).toNNReal := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let L := unitIntervalSineCoordinate n
  have hG : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  have hL : HasGaussianLaw (fun f ↦ L f) μ := (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun L
  have hV := covariance_poissonSwitchBrownianBridge_sineCoordinates n n
  change cov[fun f ↦ L f,fun f ↦ L f;μ] = _ at hV
  rw [covariance_self hL.aemeasurable,if_pos rfl] at hV
  change μ.map (fun f ↦ L f) = _
  rw [hL.map_eq_gaussianReal,integral_bridge_continuousLinearMap_zero L,hV]

theorem iIndepFun_poissonSwitchBrownianBridge_sineCoordinates :
    iIndepFun (fun n (f : C(unitInterval, ℝ)) ↦ unitIntervalSineCoordinate n f)
      (poissonSwitchBrownianBridgePathLaw:Measure _) := by
  apply iIndepFun_iff_finset.mpr
  intro s
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  have hG : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  let L : C(unitInterval, ℝ) →L[ℝ] (s → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ unitIntervalSineCoordinate i.val
  have hL : HasGaussianLaw (fun f ↦ L f) μ := (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun L
  have h : HasGaussianLaw (fun f (i : s) ↦ unitIntervalSineCoordinate i.val f) μ := hL
  apply h.iIndepFun_of_covariance_eq_zero
  intro i j hij
  rw [covariance_poissonSwitchBrownianBridge_sineCoordinates,if_neg (Subtype.coe_injective.ne hij)]

end PlanarPoissonSample

end NHBandPoisson
