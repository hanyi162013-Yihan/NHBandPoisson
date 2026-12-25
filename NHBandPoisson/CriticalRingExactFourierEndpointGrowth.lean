module

public import NHBandPoisson.CriticalRingCovarianceCusp
public import NHBandPoisson.CosineSpectrumEndpointCutoff
public import NHBandPoisson.LogarithmicLagAverage

/-! The exact covariance cusp determines the leading logarithmic
coefficient of the continuum endpoint Fourier energy. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_truncatedFrequencyEnergy_over_log_of_slope
    {w : ℤ → ℝ} (hw : ∀ j, 0 ≤ w j) (hwS : Summable w) {D : ℝ → ℝ}
    (hD : Continuous D)
    (hSeries : ∀ t : ℝ, HasSum (fun j : ℤ ↦ cosineFrequencyDrop j t*w j) (D t))
    {B : ℝ} (hB : 0 ≤ B) (hDrop : ∀ t ∈ Icc (0:ℝ) 1, D t ≤ B*t)
    {c : ℝ} (hSlope : Tendsto (fun t : ℝ ↦ D t/t) (𝓝[>] (0:ℝ)) (𝓝 c)) :
    Tendsto (fun N : ℕ ↦ truncatedFrequencyEnergy w N/Real.log (N:ℝ)) atTop
      (𝓝 (c/Real.pi^2)) := by
  let J (N : ℕ) := ∫ t in ((N:ℝ)⁻¹)..1, D t/t^2
  let A (N : ℕ) := truncatedFrequencyEnergy w N
  let L (N : ℕ) := Real.log (N:ℝ)
  let M := (Real.pi^2/2+2)*B+2*(∑' j, w j)
  have hL : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hJ := tendsto_integral_div_sq_over_log_of_slope hD hSlope
  have hE : Tendsto (fun N ↦ (J N-Real.pi^2*A N)/L N) atTop (𝓝 0) := by
    have ht : Tendsto (fun N ↦ M/L N) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,Function.comp_apply,mul_zero] using
        (tendsto_inv_atTop_zero.comp hL).const_mul M
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ ht
    filter_upwards [eventually_gt_atTop (0:ℕ),hL.eventually (eventually_gt_atTop (0:ℝ))] with N hN hLn
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos hLn]
    exact div_le_div_of_nonneg_right
      (abs_integral_cosineSpectrum_div_sq_sub_truncatedEnergy_le hw hwS hSeries hB hDrop hN) hLn.le
  have hR := (hJ.sub hE).div_const (Real.pi^2)
  rw [sub_zero] at hR
  refine hR.congr fun N ↦ ?_
  change ((J N/L N)-((J N-Real.pi^2*A N)/L N))/Real.pi^2 = A N/L N
  rw [← sub_div,sub_sub_cancel]
  field_simp [Real.pi_pos.ne']

theorem tendsto_criticalMass_truncatedFrequencyEnergy_over_log
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real E))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hStat : ∀ u : UnitAddCircle, (R.map ringPeriodicPath).map (circleMassTranslate u) = R.map ringPeriodicPath)
    (hMarginal : ∀ t : unitInterval, (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f 0)) :
    let μ := (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
    let K := circleMassCovariancePath μ
    let w (j : ℤ) := ∫ f, ‖circleMassFourierCoordinate j f‖^2 ∂μ
    Tendsto (fun N : ℕ ↦ truncatedFrequencyEnergy w N/Real.log (N:ℝ)) atTop
      (𝓝 (3*a^2*(1+(K 0).re)/(4*Real.pi^2))) := by
  intro μ K w
  let D (t : ℝ) := (K 0).re-(K (t:UnitAddCircle)).re
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
  have hSeries := hasSum_circleMassCovariancePath_fourierSeries (R.map ringPeriodicPath)
    (integrable_norm_pow_map_ringPeriodicPath R 2 hN) hStat
  have hAt := Complex.reCLM.hasSum ((ContinuousMap.evalCLM ℂ (0:UnitAddCircle)).hasSum hSeries)
  have hwS : Summable w := by
    have h : HasSum w (K 0).re := by
      simpa only [μ,K,w,ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,smul_eq_mul,
        Complex.reCLM_apply,fourier_eval_zero,mul_one,Complex.ofReal_re] using hAt
    exact h.summable
  have hD : Continuous D := continuous_const.sub
    (Complex.continuous_re.comp (K.continuous.comp (AddCircle.continuous_mk' (1:ℝ))))
  have hS (t : ℝ) : HasSum (fun j : ℤ ↦ cosineFrequencyDrop j t*w j) (D t) :=
    hasSum_fourier_covarianceDrop_cos hSeries t
  obtain ⟨M,hM,hInc,_⟩ := exists_uniform_unitIntervalMassIncrementEnergy_bounds ha hC R hComp
  have hDrop (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : D t ≤ (M/2)*t := by
    let u : unitInterval := ⟨t,ht⟩
    have h := integral_unitIntervalMassIncrementSq_eq_covarianceDifference R hN hLoop hStat u
    change unitIntervalMassIncrementEnergy (R : Measure C(unitInterval, ℝ)) u = 2*D t at h
    have hh := (hInc u).2
    rw [h] at hh
    change 2*D t ≤ M*t at hh
    linarith only [hh]
  have hSlope : Tendsto (fun t ↦ D t/t) (𝓝[>] (0:ℝ))
      (𝓝 ((3*a^2/4)*(1+(K 0).re))) :=
    tendsto_ringMassCovarianceDrop_div_nhdsGT ha hC R hComp hLoop hStat hMarginal
  have h := tendsto_truncatedFrequencyEnergy_over_log_of_slope (fun j ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    hwS hD hS (by positivity : 0 ≤ M/2) hDrop hSlope
  convert h using 2
  ring

theorem tendsto_criticalRingWindow_truncatedFrequencyEnergy_over_log_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C)
    (hComp : ∀ E : Set C(unitInterval, ℝ), MeasurableSet E →
      (R : Measure C(unitInterval, ℝ)).real E ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath (Real.sqrt ρ)) : Measure C(unitInterval, ℝ)).real E)) :
    let μ := (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
    let K := circleMassCovariancePath μ
    let w (j : ℤ) := ∫ f, ‖circleMassFourierCoordinate j f‖^2 ∂μ
    Tendsto (fun N : ℕ ↦ truncatedFrequencyEnergy w N/Real.log (N:ℝ)) atTop
      (𝓝 (3*ρ*(1+(K 0).re)/(4*Real.pi^2))) := by
  have hLoop := ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak
  have hStat := ringWindowScaledMassProbability_weakLimit_circleLaw_translate
    m k hk hK left U hU hBulk hCount hWeak
  have hMarginal : ∀ t : unitInterval, (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f 0) := by
    apply measure_map_eval_eq_of_circleEval_stationary R hLoop
    intro a
    simpa only [zero_add] using ringWindowScaledMassProbability_weakLimit_circleEval_shift
      m k hk hK left U hU hBulk hCount hWeak (fun _ : Unit ↦ (0:UnitAddCircle)) a
  simpa only [Real.sq_sqrt hρ.le] using tendsto_criticalMass_truncatedFrequencyEnergy_over_log
    (Real.sqrt_pos.mpr hρ) hC R hComp hLoop hStat hMarginal

end NHBandPoisson
