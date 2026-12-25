module

public import NHBandPoisson.CriticalRingExpectedFourierEnergy

/-! A stationary circle profile's covariance has an absolutely and
uniformly convergent Fourier series. Its coefficients are the expected
squared norms of the centered Fourier coordinates. -/

@[expose] public noncomputable section

open AddCircle Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ComplexConjugate

namespace NHBandPoisson

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem integrable_continuousMap_circle {E : Type*} [NormedAddCommGroup E]
    (f : C(UnitAddCircle, E)) : Integrable f haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

def circleFourierCoefficientCLM (n : ℤ) : C(UnitAddCircle, ℂ) →L[ℂ] ℂ :=
  ({ toFun := fun f ↦ fourierCoeff f n
     map_add' := fun f g ↦ congrFun (fourierCoeff.add
       (integrable_continuousMap_circle f) (integrable_continuousMap_circle g)) n
     map_smul' := fun c f ↦ fourierCoeff.const_smul f c n } :
    C(UnitAddCircle, ℂ) →ₗ[ℂ] ℂ).mkContinuous 1 (fun f ↦ by
      rw [one_mul]
      change ‖∫ t : UnitAddCircle, fourier (-n) t*f t ∂haarAddCircle‖ ≤ ‖f‖
      refine (norm_integral_le_integral_norm _).trans ?_
      have hF : Integrable (fun t : UnitAddCircle ↦ fourier (-n) t*f t) haarAddCircle := by
        have h : Continuous (fun t : UnitAddCircle ↦ fourier (-n) t*f t) :=
          ((fourier (-n) : C(UnitAddCircle, ℂ)).continuous).mul f.continuous
        exact h.integrable_of_hasCompactSupport (.of_compactSpace _)
      have h := integral_mono hF.norm (integrable_const ‖f‖) (fun t ↦ by
        rw [norm_mul,show ‖fourier (-n) t‖ = 1 from Circle.norm_coe _,one_mul]
        exact f.norm_coe_le_norm t)
      simpa only [integral_const,probReal_univ,one_smul] using h)

theorem circleFourierCoefficientCLM_apply (n : ℤ) (f : C(UnitAddCircle, ℂ)) :
    circleFourierCoefficientCLM n f = fourierCoeff f n := rfl

def circleMassCenteredComplexPath (f : C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℂ) :=
  (⟨Complex.ofReal,Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp (f-1)

theorem continuous_circleMassCenteredComplexPath : Continuous circleMassCenteredComplexPath :=
  ((⟨Complex.ofReal,Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).continuous_postcomp).comp
    (continuous_id.sub continuous_const)

theorem norm_circleMassCenteredComplexPath_le (f : C(UnitAddCircle, ℝ)) :
    ‖circleMassCenteredComplexPath f‖ ≤ ‖f‖+1 := by
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  change ‖((f t-1:ℝ):ℂ)‖ ≤ ‖f‖+1
  rw [Complex.norm_real]
  exact (norm_sub_le _ _).trans (by
    rw [norm_one]
    exact add_le_add (f.norm_coe_le_norm t) le_rfl)

theorem integrable_smul_circleMassCenteredComplexPath
    (R : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(UnitAddCircle, ℝ)))
    {w : C(UnitAddCircle, ℝ) → ℂ} (hw : Continuous w) (hW : ∀ f, ‖w f‖ ≤ ‖f‖+1) :
    Integrable (fun f ↦ w f • circleMassCenteredComplexPath f) (R : Measure C(UnitAddCircle, ℝ)) := by
  refine ((hN.add (integrable_const 1)).const_mul 2).mono'
    (hw.smul continuous_circleMassCenteredComplexPath).aestronglyMeasurable (ae_of_all _ fun f ↦ ?_)
  change ‖w f • circleMassCenteredComplexPath f‖ ≤ 2*(‖f‖^2+1)
  rw [norm_smul]
  exact (mul_le_mul (hW f) (norm_circleMassCenteredComplexPath_le f) (norm_nonneg _)
    (by positivity)).trans (by nlinarith [sq_nonneg (‖f‖-1)])

def circleMassCovariancePath (μ : Measure C(UnitAddCircle, ℝ)) : C(UnitAddCircle, ℂ) :=
  ∫ f, ((f 0-1:ℝ):ℂ) • circleMassCenteredComplexPath f ∂μ

theorem circleMassCovariancePath_fourierCoeff
    (R : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(UnitAddCircle, ℝ)))
    (hStat : ∀ a : UnitAddCircle, R.map (circleMassTranslate a) = R) (n : ℤ) :
    fourierCoeff (circleMassCovariancePath (R : Measure C(UnitAddCircle, ℝ))) n =
      (((∫ f, ‖circleMassFourierCoordinate n f‖^2 ∂(R : Measure C(UnitAddCircle, ℝ))) : ℝ) : ℂ) := by
  let μ := (R : Measure C(UnitAddCircle, ℝ))
  let F := circleMassCenteredComplexPath
  let Z := circleMassFourierCoordinate n
  let K := circleMassCovariancePath μ
  let J (f : C(UnitAddCircle, ℝ)) := F f 0*Z f
  let c := ∫ f, J f ∂μ
  let H : C(UnitAddCircle, ℂ) := ∫ f, Z f • F f ∂μ
  have h0 (f : C(UnitAddCircle, ℝ)) : ‖F f 0‖ ≤ ‖f‖+1 :=
    ((F f).norm_coe_le_norm 0).trans (norm_circleMassCenteredComplexPath_le f)
  have hKI : Integrable (fun f ↦ F f 0 • F f) μ := integrable_smul_circleMassCenteredComplexPath R hN
    ((continuous_eval_const (0:UnitAddCircle)).comp continuous_circleMassCenteredComplexPath) h0
  have hHI : Integrable (fun f ↦ Z f • F f) μ := integrable_smul_circleMassCenteredComplexPath R hN
    (continuous_circleMassFourierCoordinate n) (norm_circleMassFourierCoordinate_le n)
  have hK : fourierCoeff K n = c := by
    change circleFourierCoefficientCLM n (∫ f, F f 0 • F f ∂μ) = c
    rw [← (circleFourierCoefficientCLM n).integral_comp_comm hKI]
    apply integral_congr_ae
    exact ae_of_all _ fun f ↦ by
      change circleFourierCoefficientCLM n (F f 0 • F f) = J f
      rw [map_smul]
      rfl
  have hJ : Continuous J :=
    ((continuous_eval_const _).comp continuous_circleMassCenteredComplexPath).mul
      (continuous_circleMassFourierCoordinate n)
  have hH (u : UnitAddCircle) : H u = fourier (-n) u*c := by
    let T := circleMassTranslate u
    have hT := (continuous_circleMassTranslate u).measurable
    have hMap : μ.map T = μ := congrArg ProbabilityMeasure.toMeasure (hStat u)
    have hJu (f : C(UnitAddCircle, ℝ)) : J (T f) = fourier n u*(Z f*F f u) := by
      change F (circleMassTranslate u f) 0*circleMassFourierCoordinate n (circleMassTranslate u f) = _
      rw [circleMassFourierCoordinate_translate]
      have he : F (circleMassTranslate u f) 0 = F f u := by
        change ((f (0+u)-1:ℝ):ℂ) = ((f u-1:ℝ):ℂ)
        rw [zero_add]
      rw [he]
      ring
    have hE : c = fourier n u*H u := by
      have h : (∫ f, J f ∂μ.map T) = ∫ f, J (T f) ∂μ :=
        integral_map hT.aemeasurable hJ.aestronglyMeasurable
      rw [hMap] at h
      calc
        c = ∫ f, J (T f) ∂μ := h
        _ = ∫ f, fourier n u*(Z f*F f u) ∂μ := integral_congr_ae (ae_of_all _ hJu)
        _ = fourier n u*(∫ f, Z f*F f u ∂μ) := integral_const_mul _ _
        _ = fourier n u*H u := by
          change _ = fourier n u*(ContinuousMap.evalCLM ℂ u) H
          unfold H
          rw [← (ContinuousMap.evalCLM ℂ u).integral_comp_comm hHI]
          rfl
    rw [hE,← mul_assoc,← fourier_add,neg_add_cancel,fourier_zero,one_mul]
  have hHe : H = c • (fourier (-n) : C(UnitAddCircle, ℂ)) := by
    ext u
    rw [hH,ContinuousMap.smul_apply,smul_eq_mul,mul_comm]
  have hHC : fourierCoeff H (-n) = c := by
    rw [hHe,← circleFourierCoefficientCLM_apply,map_smul,circleFourierCoefficientCLM_apply,
      fourierCoeff_fourier,Pi.single_eq_same,smul_eq_mul,mul_one]
  have hWeight : fourierCoeff H (-n) =
      (((∫ f, ‖Z f‖^2 ∂μ):ℝ):ℂ) := by
    change circleFourierCoefficientCLM (-n) (∫ f, Z f • F f ∂μ) = _
    rw [← (circleFourierCoefficientCLM (-n)).integral_comp_comm hHI,← integral_complex_ofReal (f := fun f ↦ ‖Z f‖^2) (μ := μ)]
    apply integral_congr_ae
    apply ae_of_all
    intro f
    change circleFourierCoefficientCLM (-n) (Z f • F f) = ((‖Z f‖^2:ℝ):ℂ)
    rw [map_smul,smul_eq_mul]
    change Z f*circleMassFourierCoordinate (-n) f = _
    rw [circleMassFourierCoordinate_neg,Complex.mul_conj,← Complex.sq_norm]
  exact hK.trans (hHC.symm.trans hWeight)

theorem hasSum_circleMassCovariancePath_fourierSeries
    (R : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(UnitAddCircle, ℝ)))
    (hStat : ∀ a : UnitAddCircle, R.map (circleMassTranslate a) = R) :
    let μ := (R : Measure C(UnitAddCircle, ℝ))
    HasSum (fun n : ℤ ↦ (((∫ f, ‖circleMassFourierCoordinate n f‖^2 ∂μ):ℝ):ℂ) • fourier n)
      (circleMassCovariancePath μ) := by
  intro μ
  have h := hasSum_integral_sq_circleMassFourierCoordinate R hN
  let w (n : ℤ) : ℝ := ∫ f, ‖circleMassFourierCoordinate n f‖^2 ∂μ
  let K := circleMassCovariancePath μ
  have hCoeff (n : ℤ) : fourierCoeff K n = (w n:ℂ) :=
    circleMassCovariancePath_fourierCoeff R hN hStat n
  have hS : Summable (fourierCoeff K) := by
    rw [funext hCoeff]
    exact Complex.summable_ofReal.mpr h.summable
  have he := hasSum_fourier_series_of_summable hS
  rw [show (fun n : ℤ ↦ fourierCoeff K n • fourier n) =
      (fun n : ℤ ↦ (w n:ℂ) • fourier n) from funext fun n ↦ congrArg (· • fourier n) (hCoeff n)] at he
  exact he

theorem circleMassCovariancePath_apply
    (R : ProbabilityMeasure C(UnitAddCircle, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(UnitAddCircle, ℝ))) (t : UnitAddCircle) :
    circleMassCovariancePath (R : Measure C(UnitAddCircle, ℝ)) t =
      ∫ f, (((f 0-1)*(f t-1):ℝ):ℂ) ∂(R : Measure C(UnitAddCircle, ℝ)) := by
  let F := circleMassCenteredComplexPath
  have hW (f : C(UnitAddCircle, ℝ)) : ‖F f 0‖ ≤ ‖f‖+1 :=
    ((F f).norm_coe_le_norm 0).trans (norm_circleMassCenteredComplexPath_le f)
  have hI : Integrable (fun f ↦ F f 0 • F f) (R : Measure C(UnitAddCircle, ℝ)) :=
    integrable_smul_circleMassCenteredComplexPath R hN
      ((continuous_eval_const (0:UnitAddCircle)).comp continuous_circleMassCenteredComplexPath) hW
  change (ContinuousMap.evalCLM ℂ t) (∫ f, F f 0 • F f ∂(R : Measure C(UnitAddCircle, ℝ))) = _
  rw [← (ContinuousMap.evalCLM ℂ t).integral_comp_comm hI]
  apply integral_congr_ae
  exact ae_of_all _ fun f ↦ by
    change (((f 0-1:ℝ):ℂ)*((f t-1:ℝ):ℂ)) = (((f 0-1)*(f t-1):ℝ):ℂ)
    rw [Complex.ofReal_mul]

theorem ringPeriodicPath_apply_coe_of_loop (f : C(unitInterval, ℝ)) (hf : f 1 = f 0)
    (t : unitInterval) : ringPeriodicPath f ((t:ℝ):UnitAddCircle) = f t := by
  rcases lt_or_eq_of_le t.property.2 with ht | ht
  · change ringPeriodicPathEval f ((t:ℝ):UnitAddCircle) = f t
    rw [ringPeriodicPathEval_coe ⟨t.property.1,ht⟩,hf,sub_self,mul_zero,sub_zero]
  · have h0 : (0:ℝ) ∈ Ico 0 1 := ⟨le_rfl,zero_lt_one⟩
    have h0' : (⟨0,⟨h0.1,h0.2.le⟩⟩ : unitInterval) = 0 := Subtype.ext rfl
    have he : t = 1 := Subtype.ext ht
    change ringPeriodicPathEval f ((t:ℝ):UnitAddCircle) = f t
    rw [ht,AddCircle.coe_period,← AddCircle.coe_zero,ringPeriodicPathEval_coe h0,
      h0',zero_mul,sub_zero,he,hf]

theorem circleMassCovariancePath_map_ringPeriodicPath_eq
    (R : ProbabilityMeasure C(unitInterval, ℝ))
    (hN : Integrable (fun f ↦ ‖f‖^2) (R : Measure C(unitInterval, ℝ)))
    (hLoop : ∀ᵐ f ∂(R : Measure C(unitInterval, ℝ)), f 1 = f 0) (t : unitInterval) :
    circleMassCovariancePath (R.map ringPeriodicPath : Measure C(UnitAddCircle, ℝ))
      ((t:ℝ):UnitAddCircle) = (ringMassProfileCovariance (R : Measure C(unitInterval, ℝ)) t:ℂ) := by
  have h := integrable_norm_pow_map_ringPeriodicPath R 2 hN
  let u := ((t:ℝ):UnitAddCircle)
  rw [circleMassCovariancePath_apply (R.map ringPeriodicPath) h u,ringMassProfileCovariance_apply R hN]
  let F (f : C(UnitAddCircle, ℝ)) := (((f 0-1)*(f u-1):ℝ):ℂ)
  have hF : Continuous F := Complex.continuous_ofReal.comp
    (((continuous_eval_const _).sub continuous_const).mul ((continuous_eval_const _).sub continuous_const))
  rw [ProbabilityMeasure.toMeasure_map]
  change (∫ f, F f ∂(R : Measure C(unitInterval, ℝ)).map ringPeriodicPath) = _
  rw [integral_map continuous_ringPeriodicPath.measurable.aemeasurable hF.aestronglyMeasurable,
    ← integral_complex_ofReal (f := fun (f : C(unitInterval, ℝ)) ↦ (f 0-1)*(f t-1))]
  apply integral_congr_ae
  filter_upwards [hLoop] with f hf
  have h0 : ringPeriodicPath f 0 = f 0 := by
    simpa only [show ((0:unitInterval):ℝ) = 0 from rfl,AddCircle.coe_zero] using
      ringPeriodicPath_apply_coe_of_loop f hf 0
  simp only [F,u,h0,ringPeriodicPath_apply_coe_of_loop f hf t]

theorem hasSum_ringWindowMassCovarianceFourierSeries_of_weakLimit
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
    let K := circleMassCovariancePath S
    HasSum (fun n : ℤ ↦ (((∫ f, ‖circleMassFourierCoordinate n f‖^2 ∂S):ℝ):ℂ) • fourier n) K ∧
      ∀ t : unitInterval, K ((t:ℝ):UnitAddCircle) =
        (ringMassProfileCovariance (R : Measure C(unitInterval, ℝ)) t:ℂ) := by
  have hN := (integrable_massProfile_moments_of_normalizedBridge_comparison ha hC R hComp 2).1
  exact ⟨hasSum_circleMassCovariancePath_fourierSeries (R.map ringPeriodicPath)
    (integrable_norm_pow_map_ringPeriodicPath R 2 hN)
    (ringWindowScaledMassProbability_weakLimit_circleLaw_translate m k hk hK left U hU hBulk hCount hWeak),
    circleMassCovariancePath_map_ringPeriodicPath_eq R hN
      (ae_ringWindowScaledMassProbability_weakLimit_one_eq_zero m k left U hWeak)⟩

end NHBandPoisson
