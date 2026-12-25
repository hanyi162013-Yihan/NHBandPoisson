module

public import NHBandPoisson.CircleMassFourierEnergy

/-! For the averaged critical limit, the centered Fourier energies
sum to the on-site variance and the zero mode vanishes. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem integrable_norm_pow_map_ringPeriodicPath
    (R : ProbabilityMeasure C(unitInterval, ℝ)) (p : ℕ)
    (hN : Integrable (fun f ↦ ‖f‖^p) (R : Measure C(unitInterval, ℝ))) :
    Integrable (fun f ↦ ‖f‖^p) (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ)) := by
  have hC : Continuous (fun f : C(UnitAddCircle, ℝ) ↦ ‖f‖^p) := continuous_norm.pow p
  rw [ProbabilityMeasure.toMeasure_map,integrable_map_measure hC.aestronglyMeasurable
    continuous_ringPeriodicPath.measurable.aemeasurable]
  refine (hN.const_mul ((3:ℝ)^p)).mono' (hC.comp continuous_ringPeriodicPath).aestronglyMeasurable ?_
  apply ae_of_all
  intro f
  change ‖‖ringPeriodicPath f‖^p‖ ≤ 3^p*‖f‖^p
  rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_ringPeriodicPath_le f) _

theorem circleMassEnergy_ringPeriodicPath_eq_participationGap
    (f : C(unitInterval, ℝ)) (hLoop : f 1 = f 0) (hMean : unitIntervalPathMean f = 1) :
    circleMassEnergy (ringPeriodicPath f) = (unitIntervalMassStatistics f).1-1 := by
  unfold circleMassEnergy
  rw [integral_comp_ringPeriodicPath_eq f hLoop (fun x ↦ (x-1)^2)]
  let G : C(unitInterval, ℝ) := (f-1)^2
  change (∫ t, G (projIcc 0 1 zero_le_one t) ∂unitIntervalUniformReal) = _
  rw [← unitIntervalPathMean_eq_integral]
  unfold G
  have he : (f-1)^2 = f^2-(2:ℝ) • f+1 := by
    ext t
    simp only [ContinuousMap.pow_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
      ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
    ring
  rw [he,map_add,map_sub,map_smul,hMean,unitIntervalPathMean_one,smul_eq_mul]
  change unitIntervalPathMean (f^2)-2*1+1 = unitIntervalPathMean (f^2)-1
  ring

theorem hasSum_expected_sq_ringPeriodicMassFourierCoordinate
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ)))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0)
    (hMean : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), unitIntervalPathMean f = 1)
    (hMarginal : ∀ t : unitInterval, (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f 0)) :
    let S := (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
    HasSum (fun n : ℤ ↦ ∫ f, ‖circleMassFourierCoordinate n f‖^2 ∂S)
        (ringMassProfileCovariance (R : Measure C(unitInterval, ℝ)) 0) ∧
      (∀ᵐ f ∂S, circleMassFourierCoordinate 0 f = 0) := by
  intro S
  have hI := integrable_norm_pow_map_ringPeriodicPath R 2 hN
  have hSum := hasSum_integral_sq_circleMassFourierCoordinate (R.map ringPeriodicPath) hI
  have hG : Measurable circleMassEnergy := by
    have hm : Measurable (fun f : C(UnitAddCircle, ℝ) ↦ ∑' n : ℤ, ‖circleMassFourierCoordinate n f‖^2) :=
      Measurable.tsum (fun n ↦ ((continuous_circleMassFourierCoordinate n).norm.pow 2).measurable)
    exact (funext (fun f ↦ (hasSum_sq_circleMassFourierCoordinate f).tsum_eq)) ▸ hm
  have hE : (∫ f, circleMassEnergy f ∂S) = ringMassProfileCovariance (R : Measure C(unitInterval, ℝ)) 0 := by
    unfold S
    rw [ProbabilityMeasure.toMeasure_map,integral_map continuous_ringPeriodicPath.measurable.aemeasurable
      hG.aestronglyMeasurable]
    calc
      _ = ∫ f, (unitIntervalMassStatistics f).1-1 ∂(R : Measure C(unitInterval, ℝ)) := by
        apply integral_congr_ae
        filter_upwards [hLoop,hMean] with f hf hμ
        exact circleMassEnergy_ringPeriodicPath_eq_participationGap f hf hμ
      _ = _ := integral_participationGap_eq_ringMassProfileCovariance_zero R hN hMean hMarginal
  refine ⟨hE ▸ hSum,?_⟩
  have hM : MeasurableSet {f : C(UnitAddCircle, ℝ) | circleMassFourierCoordinate 0 f = 0} :=
    measurableSet_eq_fun (continuous_circleMassFourierCoordinate 0).measurable measurable_const
  unfold S
  rw [ProbabilityMeasure.toMeasure_map]
  apply (ae_map_iff continuous_ringPeriodicPath.measurable.aemeasurable hM).mpr
  filter_upwards [hLoop,hMean] with f hf hμ
  exact circleMassFourierCoordinate_zero_of_mean_one
    ((integral_ringPeriodicPath_eq_unitIntervalPathMean f hf).trans hμ)

theorem hasSum_expected_ringWindowMassFourier_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hComp : ∀ V : Set C(unitInterval, ℝ), MeasurableSet V →
      (R : Measure C(unitInterval, ℝ)).real V ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real V)) :
    let S := (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
    HasSum (fun n : ℤ ↦ ∫ f, ‖circleMassFourierCoordinate n f‖^2 ∂S)
        (ringMassProfileCovariance (R : Measure C(unitInterval, ℝ)) 0) ∧
      (∀ᵐ f ∂S, circleMassFourierCoordinate 0 f = 0) := by
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
  have hLoop := ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak
  apply hasSum_expected_sq_ringPeriodicMassFourierCoordinate R hN hLoop
    (ae_unitIntervalPathMean_eq_one_of_ac_normalizedBridge a (absolutelyContinuous_of_measureReal_le_sqrt hComp))
  apply measure_map_eval_eq_of_circleEval_stationary R hLoop
  intro u
  simpa only [zero_add] using ringWindowScaledMassProbability_weakLimit_circleEval_shift
    m k hk hK left U hU hBulk hCount hWeak (fun _ : Unit ↦ (0:UnitAddCircle)) u

theorem integrable_and_integral_ringWindowMassFourierProduct_of_weakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hComp : ∀ V : Set C(unitInterval, ℝ), MeasurableSet V →
      (R : Measure C(unitInterval, ℝ)).real V ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath a) : Measure C(unitInterval, ℝ)).real V))
    {I : Type*} (s : Finset I) (n : I → ℤ) :
    let S := (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
    Integrable (fun f ↦ ∏ i ∈ s, circleMassFourierCoordinate (n i) f) S ∧
      ((∑ i ∈ s, n i) ≠ 0 →
        (∫ f, ∏ i ∈ s, circleMassFourierCoordinate (n i) f ∂S) = 0) := by
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp s.card).1
  exact ⟨integrable_circleMassFourierProduct (R.map ringPeriodicPath) s n
    (integrable_norm_pow_map_ringPeriodicPath R s.card hN),
    integral_circleMassFourierProduct_eq_zero_of_nonzero_sum (R.map ringPeriodicPath)
      (ringWindowScaledMassProbability_weakLimit_circleLaw_translate m k hk hK left U hU hBulk hCount hWeak) s n⟩

end NHBandPoisson
