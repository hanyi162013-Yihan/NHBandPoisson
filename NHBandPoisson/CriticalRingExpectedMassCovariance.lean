module

public import NHBandPoisson.CriticalRingExpectedMassStationaryMean
public import NHBandPoisson.CriticalRingMassStatisticsGap

/-! A stationary normalized mass profile has positive on-site variance
and negative covariance at some nonzero separation. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

def ringMassProfileCovariance (R : Measure C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ∫ f, (f 0-1) • (f-1) ∂R

theorem integrable_ringMassProfileCovariance_integrand
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ))) :
    Integrable (fun f : C(unitInterval, ℝ) ↦ (f 0-1) • (f-1))
      (R : Measure C(unitInterval, ℝ)) := by
  have hA : Continuous (fun f : C(unitInterval, ℝ) ↦ f 0-1) :=
    (continuous_eval_const (0:unitInterval)).sub continuous_const
  have hB : Continuous (fun f : C(unitInterval, ℝ) ↦ f-1) := continuous_id.sub continuous_const
  have hC := hA.smul hB
  have hDom (f : C(unitInterval, ℝ)) : ‖(f 0-1) • (f-1)‖ ≤ 2*(‖f‖^2+1) := by
    have ht : ‖f 0-(1:ℝ)‖ ≤ ‖f‖+1 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; exact add_le_add (ContinuousMap.norm_coe_le_norm f 0) le_rfl)
    have hB : ‖f-(1:C(unitInterval, ℝ))‖ ≤ ‖f‖+1 := by
      exact (norm_sub_le _ _).trans_eq (by rw [norm_one])
    rw [norm_smul]
    exact (mul_le_mul ht hB (norm_nonneg _) (by positivity)).trans (by nlinarith [sq_nonneg (‖f‖-1)])
  exact ((hN.add (integrable_const 1)).const_mul 2).mono' hC.aestronglyMeasurable
    (ae_of_all _ hDom)

theorem ringMassProfileCovariance_apply
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ))) (t : unitInterval) :
    ringMassProfileCovariance (R : Measure C(unitInterval, ℝ)) t =
      ∫ f, (f 0-1)*(f t-1) ∂(R : Measure C(unitInterval, ℝ)) := by
  change (ContinuousMap.evalCLM ℝ t) (ringMassProfileCovariance (R : Measure C(unitInterval, ℝ))) = _
  unfold ringMassProfileCovariance
  rw [← (ContinuousMap.evalCLM ℝ t).integral_comp_comm
    (integrable_ringMassProfileCovariance_integrand R hN)]
  simp only [ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,ContinuousMap.sub_apply,
    ContinuousMap.one_apply,smul_eq_mul]

theorem ringMassProfileCovariance_signs
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ)))
    (hMean : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), unitIntervalPathMean f = 1)
    (hNot : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f ≠ 1)
    (hMarginal : ∀ t : unitInterval, (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f 0)) :
    let K := ringMassProfileCovariance (R : Measure C(unitInterval, ℝ))
    0 < K 0 ∧ unitIntervalPathMean K = 0 ∧ ∃ t : unitInterval, K t < 0 := by
  intro K
  let μ := (R : Measure C(unitInterval, ℝ))
  have hI := integrable_ringMassProfileCovariance_integrand R hN
  have hSq : Integrable (fun f : C(unitInterval, ℝ) ↦ (f 0-1)^2) μ := by
    have he := (ContinuousMap.evalCLM ℝ (0:unitInterval)).integrable_comp hI
    simpa only [Function.comp_def,ContinuousMap.evalCLM_apply,ContinuousMap.smul_apply,
      ContinuousMap.sub_apply,ContinuousMap.one_apply,smul_eq_mul,pow_two] using he
  have hK₀ : 0 < K 0 := by
    rw [show K 0 = ∫ f, (f 0-1)^2 ∂μ from by
      simpa only [pow_two] using ringMassProfileCovariance_apply R hN 0]
    by_contra! hZero
    have hEq : (∫ f, (f 0-1)^2 ∂μ) = 0 :=
      hZero.antisymm (integral_nonneg fun _ ↦ sq_nonneg _)
    have hAE := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hSq).mp hEq
    have h₀ : ∀ᵐ f ∂μ, f 0 = 1 := by
      filter_upwards [hAE] with f hf
      change (f 0-1)^2 = 0 at hf
      nlinarith only [hf]
    have hEach (t : unitInterval) : ∀ᵐ f ∂μ, f t = 1 := by
      have hS := measurableSet_singleton (1:ℝ)
      have h := (ae_map_iff (ContinuousMap.measurable_eval (0:unitInterval)).aemeasurable hS).mpr
        (show ∀ᵐ f ∂μ, f 0 ∈ ({1}:Set ℝ) from h₀)
      rw [← hMarginal t] at h
      exact (ae_map_iff (ContinuousMap.measurable_eval t).aemeasurable hS).mp h
    obtain ⟨D,hD,hDense⟩ := TopologicalSpace.exists_countable_dense unitInterval
    have hAll : ∀ᵐ f ∂μ, ∀ t ∈ D, f t = 1 := (ae_ball_iff hD).mpr fun t _ ↦ hEach t
    obtain ⟨f,hF,hNf⟩ := (hAll.and hNot).exists
    apply hNf
    ext t
    exact congrFun (Continuous.ext_on hDense f.continuous continuous_const hF) t
  have hMeanK : unitIntervalPathMean K = 0 := by
    unfold K ringMassProfileCovariance
    rw [← unitIntervalPathMean.integral_comp_comm hI]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hMean] with f hf
    rw [map_smul,map_sub,hf,unitIntervalPathMean_one,sub_self,smul_zero]
  refine ⟨hK₀,hMeanK,?_⟩
  by_contra! hPos
  have hNe : K ≠ 0 := by
    intro he
    rw [he,ContinuousMap.zero_apply] at hK₀
    exact lt_irrefl 0 hK₀
  have h := unitIntervalPathMean_pos_of_nonneg_of_ne_zero K hPos hNe
  exact h.ne' hMeanK

theorem integral_participationGap_eq_ringMassProfileCovariance_zero
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ)))
    (hMean : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), unitIntervalPathMean f = 1)
    (hMarginal : ∀ t : unitInterval, (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f t) =
      (R : Measure C(unitInterval, ℝ)).map (fun f ↦ f 0)) :
    (∫ f, (unitIntervalMassStatistics f).1-1 ∂(R : Measure C(unitInterval, ℝ))) =
      ringMassProfileCovariance (R : Measure C(unitInterval, ℝ)) 0 := by
  let μ := (R : Measure C(unitInterval, ℝ))
  let G (f : C(unitInterval, ℝ)) := (f-1)^2
  have hG : Continuous G := (continuous_id.sub continuous_const).pow 2
  have hI : Integrable G μ := by
    refine ((hN.add (integrable_const 1)).const_mul 2).mono' hG.aestronglyMeasurable
      (ae_of_all _ fun f ↦ ?_)
    change ‖(f-1)^2‖ ≤ 2*(‖f‖^2+1)
    have h := (norm_sub_le f (1:C(unitInterval, ℝ))).trans_eq
      (show ‖f‖+‖(1:C(unitInterval, ℝ))‖ = ‖f‖+1 by rw [norm_one])
    refine (norm_pow_le _ _).trans ((pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_)
    nlinarith [sq_nonneg (‖f‖-1)]
  let g := ∫ f, G f ∂μ
  let K := ringMassProfileCovariance μ
  have hEqual (t : unitInterval) : (∫ f, (f t-1)^2 ∂μ) = ∫ f, (f 0-1)^2 ∂μ := by
    let F (x : ℝ) := (x-1)^2
    have hF : Continuous F := (continuous_id.sub continuous_const).pow 2
    change (∫ f, F (f t) ∂μ) = ∫ f, F (f 0) ∂μ
    rw [← integral_map (ContinuousMap.measurable_eval t).aemeasurable hF.aestronglyMeasurable,
      ← integral_map (ContinuousMap.measurable_eval (0:unitInterval)).aemeasurable hF.aestronglyMeasurable,
      hMarginal t]
  have hMeanEq : (∫ f, (unitIntervalMassStatistics f).1-1 ∂μ) = unitIntervalPathMean g := by
    unfold g
    rw [← unitIntervalPathMean.integral_comp_comm hI]
    apply integral_congr_ae
    filter_upwards [hMean] with f hf
    change unitIntervalPathMean (f^2)-1 = unitIntervalPathMean ((f-1)^2)
    have he : (f-1)^2 = f^2-(2:ℝ) • f+1 := by
      ext t
      simp only [ContinuousMap.pow_apply,ContinuousMap.sub_apply,ContinuousMap.one_apply,
        ContinuousMap.add_apply,ContinuousMap.smul_apply,smul_eq_mul]
      ring
    rw [he,map_add,map_sub,map_smul,hf,unitIntervalPathMean_one,smul_eq_mul]
    ring
  have hBar : g = (K 0) • (1:C(unitInterval, ℝ)) := by
    ext t
    rw [ContinuousMap.smul_apply,ContinuousMap.one_apply,smul_eq_mul,mul_one]
    change (ContinuousMap.evalCLM ℝ t) g = K 0
    unfold g
    rw [← (ContinuousMap.evalCLM ℝ t).integral_comp_comm hI]
    change (∫ f, (f t-1)^2 ∂μ) = K 0
    exact (hEqual t).trans (by simpa only [K,pow_two] using (ringMassProfileCovariance_apply R hN 0).symm)
  rw [hMeanEq,hBar,map_smul,unitIntervalPathMean_one,smul_eq_mul,mul_one]

theorem ringMassProfileCovariance_signs_of_windowWeakLimit
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    {ratio C : ℝ} (hRatio : 0 < ratio) (hC : 0 < C)
    (hComp : ∀ S : Set C(unitInterval, ℝ), MeasurableSet S →
      (R : Measure C(unitInterval, ℝ)).real S ≤ C*Real.sqrt
        (((quadraticRingBrownianBridgePathLaw 0 le_rfl zero_lt_one).map
          (unitIntervalNormalizedExponentialPath (Real.sqrt ratio)) : Measure C(unitInterval, ℝ)).real S)) :
    let K := ringMassProfileCovariance (R : Measure C(unitInterval, ℝ))
    0 < K 0 ∧ unitIntervalPathMean K = 0 ∧ ∃ t : unitInterval, K t < 0 := by
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison
    (Real.sqrt_pos.mpr hRatio) hC R hComp 2).1
  have hR := absolutelyContinuous_of_measureReal_le_sqrt hComp
  have hOne := measure_singleton_one_eq_zero_of_absolutelyContinuous_normalizedBridge hRatio hR
  have hNot : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f ≠ 1 :=
    (measure_eq_zero_iff_ae_notMem.mp hOne).mono
      (fun _ h hf ↦ h (mem_singleton_iff.mpr hf))
  apply ringMassProfileCovariance_signs R hN
    (ae_unitIntervalPathMean_eq_one_of_ac_normalizedBridge _ hR) hNot
  apply measure_map_eval_eq_of_circleEval_stationary R
    (ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak)
  intro u
  simpa only [zero_add] using ringWindowScaledMassProbability_weakLimit_circleEval_shift
    m k hk hK left U hU hBulk hCount hWeak (fun _ : Unit ↦ (0:UnitAddCircle)) u

theorem integral_ringMassCircleCovariance_translate
    (m k : ℕ → ℕ) (hk : ∀ n, 4 ≤ k n+1) (hK : Tendsto k atTop atTop) (left : Bool)
    (U : ℕ → Set ℂ) (hU : ∀ n, MeasurableSet (U n))
    (hBulk : ∀ᶠ n in atTop, ∀ z ∈ U n, ‖z‖ ≤ 1)
    (hCount : ∀ᶠ n in atTop, 0 < (expectedSpectrum (matrixLaw (m n+2) (k n+1))).real (U n))
    {R : ProbabilityMeasure C(unitInterval, ℝ)}
    (hWeak : Tendsto (fun n ↦ ringWindowScaledMassProbability (W := m n+2) (k n) left (U n))
      atTop (𝓝 R))
    (u v a : UnitAddCircle) :
    let μ := (R : Measure C(unitInterval, ℝ))
    (∫ f, (ringPeriodicPathEval f (u+a)-1)*(ringPeriodicPathEval f (v+a)-1) ∂μ) =
      ∫ f, (ringPeriodicPathEval f u-1)*(ringPeriodicPathEval f v-1) ∂μ := by
  intro μ
  let w (b : Bool) := if b then v else u
  let F := ringPeriodicPathEvalFamily (fun b ↦ w b+a)
  let G := ringPeriodicPathEvalFamily w
  let H (x : Bool → ℝ) := (x false-1)*(x true-1)
  have hH : Measurable H := ((measurable_pi_apply false).sub_const 1).mul
    ((measurable_pi_apply true).sub_const 1)
  have hF : Measurable F := (continuous_ringPeriodicPathEvalFamily _).measurable
  have hG : Measurable G := (continuous_ringPeriodicPathEvalFamily _).measurable
  have hEq := congrArg ProbabilityMeasure.toMeasure
    (ringWindowScaledMassProbability_weakLimit_circleEval_shift m k hk hK left U hU hBulk hCount hWeak w a)
  simp only [ProbabilityMeasure.toMeasure_map] at hEq
  change (∫ f, H (F f) ∂μ) = ∫ f, H (G f) ∂μ
  rw [← integral_map hF.aemeasurable hH.aestronglyMeasurable,
    ← integral_map hG.aemeasurable hH.aestronglyMeasurable]
  exact congrArg (fun ν : Measure (Bool → ℝ) ↦ ∫ x, H x ∂ν) hEq

end NHBandPoisson
