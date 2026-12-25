module

public import NHBandPoisson.PoissonSwitchBridgeWeightedCovariance
public import NHBandPoisson.UnitIntervalPeriodicBridgeKernel
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! The mean-zero real Fourier coordinates of the bridge are independent Gaussian
random variables. They are also the coordinates of the spatially centered bridge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgePeriodicVariance (n : ℕ) : ℝ :=
  poissonSwitchVarianceRate / unitIntervalPeriodicFrequency n ^ 2

theorem poissonSwitchBridgePeriodicVariance_pos (n : ℕ) :
    0 < poissonSwitchBridgePeriodicVariance n :=
  div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos (unitIntervalPeriodicFrequency_pos n))

set_option maxHeartbeats 12000000 in
theorem covariance_poissonSwitchBrownianBridge_periodicCoordinates (i j : ℕ × Bool) :
    cov[unitIntervalPeriodicCoordinate i.1 i.2,unitIntervalPeriodicCoordinate j.1 j.2;
      (poissonSwitchBrownianBridgePathLaw:Measure _)] =
      if i = j then poissonSwitchBridgePeriodicVariance j.1 else 0 := by
  let ν := unitIntervalUniformReal
  let P := projIcc 0 1 (show (0:ℝ) ≤ 1 from zero_le_one)
  let p (t : ℝ) := (P t:ℝ)
  let F := unitIntervalPeriodicFrequency j.1
  let U := unitIntervalPeriodicWave i.1 i.2
  let V := unitIntervalPeriodicWave j.1 j.2
  let w := unitIntervalNormalizedPeriodicMode i.1 i.2
  let v := unitIntervalNormalizedPeriodicMode j.1 j.2
  let K := unitIntervalBridgeCovarianceKernel
  let H (x : ℝ × ℝ) := K (p x.1) (p x.2)*w (P x.1)*v (P x.2)
  have hP : Continuous P := continuous_projIcc
  have hp : Continuous p := continuous_subtype_val.comp hP
  have hH : Continuous H :=
    ((continuous_unitIntervalBridgeCovarianceKernel.comp
      ((hp.comp continuous_fst).prodMk (hp.comp continuous_snd))).mul
      (w.continuous.comp (hP.comp continuous_fst))).mul (v.continuous.comp (hP.comp continuous_snd))
  have hI : Integrable H (ν.prod ν) := by
    change Integrable H ((volume.restrict (Icc (0:ℝ) 1)).prod (volume.restrict (Icc (0:ℝ) 1)))
    rw [Measure.prod_restrict]
    exact hH.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hS : ∀ᵐ t ∂ν, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hpEq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : p t = t := by
    change max 0 (min 1 t) = t
    rw [min_eq_right ht.2,max_eq_right ht.1]
  have hInner : (fun s ↦ ∫ t, H (s,t) ∂ν) =ᵐ[ν]
      fun s ↦ (2/F^2)*(U s*V s-V 0*U s) := by
    filter_upwards [hS] with s hs
    have hE : (fun t ↦ H (s,t)) =ᵐ[ν] fun t ↦ (2*U s)*(K s t*V t) := by
      filter_upwards [hS] with t ht
      change K (p s) (p t)*(Real.sqrt 2*U (p s))*(Real.sqrt 2*V (p t)) = _
      rw [hpEq hs,hpEq ht]
      rw [show K s t*(Real.sqrt 2*U s)*(Real.sqrt 2*V t) =
        (Real.sqrt 2)^2*(U s*(K s t*V t)) by ring,Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ))]
      ring
    rw [integral_congr_ae hE,integral_const_mul,
      show (∫ t, K s t*V t ∂ν) = _ from
        integral_unitIntervalBridgeCovarianceKernel_mul_periodicWave j.1 j.2 hs]
    dsimp only [F,V]
    ring
  have hU : Continuous U := continuous_unitIntervalPeriodicWave _ _
  have hV : Continuous V := continuous_unitIntervalPeriodicWave _ _
  have hUV : Integrable (fun s ↦ U s*V s) ν :=
    (hU.mul hV).continuousOn.integrableOn_compact isCompact_Icc
  have hVU : Integrable (fun s ↦ V 0*U s) ν :=
    (hU.const_mul _).continuousOn.integrableOn_compact isCompact_Icc
  have hCov := covariance_poissonSwitchBrownianBridge_weighted_integrals w v
  change cov[unitIntervalPeriodicCoordinate i.1 i.2,unitIntervalPeriodicCoordinate j.1 j.2;
    (poissonSwitchBrownianBridgePathLaw:Measure _)] =
      poissonSwitchVarianceRate*(∫ x, H x ∂ν.prod ν) at hCov
  rw [hCov,integral_prod H hI,integral_congr_ae hInner,integral_const_mul,
    integral_sub hUV hVU,integral_const_mul,
    show (∫ s, U s ∂ν) = 0 from integral_unitIntervalPeriodicWave _ _,
    show (∫ s, U s*V s ∂ν) = _ from integral_unitIntervalPeriodicWave_mul i.1 j.1 i.2 j.2,
    mul_zero,sub_zero]
  rcases i with ⟨m,a⟩
  rcases j with ⟨n,b⟩
  by_cases h : (m,a) = (n,b)
  · rw [ite_eq_left h,ite_eq_left h]
    dsimp only [F,poissonSwitchBridgePeriodicVariance]
    ring
  · rw [ite_eq_right h,ite_eq_right h,mul_zero,mul_zero]

theorem poissonSwitchBrownianBridgePathLaw_map_periodicCoordinate (i : ℕ × Bool) :
    (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).map
      (unitIntervalPeriodicCoordinate i.1 i.2) =
        gaussianReal 0 (poissonSwitchBridgePeriodicVariance i.1).toNNReal := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let L := unitIntervalPeriodicCoordinate i.1 i.2
  have hG : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  have hL : HasGaussianLaw (fun f ↦ L f) μ := (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun L
  have hV := covariance_poissonSwitchBrownianBridge_periodicCoordinates i i
  change cov[fun f ↦ L f,fun f ↦ L f;μ] = _ at hV
  rw [covariance_self hL.aemeasurable,ite_eq_left rfl] at hV
  change μ.map (fun f ↦ L f) = _
  rw [hL.map_eq_gaussianReal,integral_bridge_continuousLinearMap_zero L,hV]

theorem iIndepFun_poissonSwitchBrownianBridge_periodicCoordinates :
    iIndepFun (fun (i : ℕ × Bool) (f : C(unitInterval, ℝ)) ↦ unitIntervalPeriodicCoordinate i.1 i.2 f)
      (poissonSwitchBrownianBridgePathLaw:Measure _) := by
  apply iIndepFun_iff_finset.mpr
  intro s
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  have hG : IsGaussian μ := isGaussian_poissonSwitchBrownianBridgePathLaw
  let L : C(unitInterval, ℝ) →L[ℝ] (s → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ unitIntervalPeriodicCoordinate i.val.1 i.val.2
  have hL : HasGaussianLaw (fun f ↦ L f) μ := (IsGaussian.hasGaussianLaw_id (μ:=μ)).map_fun L
  have h : HasGaussianLaw (fun f (i : s) ↦ unitIntervalPeriodicCoordinate i.val.1 i.val.2 f) μ := hL
  apply h.iIndepFun_of_covariance_eq_zero
  intro i j hij
  rw [covariance_poissonSwitchBrownianBridge_periodicCoordinates,
    ite_eq_right (Subtype.coe_injective.ne hij)]

end NHBandPoisson.PlanarPoissonSample
