module

public import NHBandPoisson.GaussianSpectralRatio
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! The independent scalar Gaussian shift makes the finite-box mean
eigenvalue density smooth. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal BigOperators FourierTransform RealInnerProductSpace

namespace NHBandPoisson

private noncomputable def densityFourierGaussian (b : ℝ) (v : ℂ) : ℂ :=
  Complex.exp (-(b:ℂ)*(‖v‖:ℂ)^2)

private theorem norm_densityFourierGaussian (b : ℝ) (v : ℂ) :
    ‖densityFourierGaussian b v‖=Real.exp (-b*‖v‖^2) := by
  unfold densityFourierGaussian
  rw [Complex.norm_exp,← Complex.ofReal_pow,← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re]

private theorem integrable_densityFourierGaussian {b : ℝ} (hb : 0<b) :
    Integrable (densityFourierGaussian b) := by
  unfold densityFourierGaussian
  simpa only [Complex.ofReal_pow,zero_mul,add_zero] using
    GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (show 0<(b:ℂ).re from hb) 0 (0:ℂ)

private theorem integrable_pow_norm_densityFourierGaussian {b : ℝ} (hb : 0<b) (n : ℕ) :
    Integrable (fun v : ℂ ↦ ‖v‖^n*‖densityFourierGaussian b v‖) := by
  let a := b/2
  have ha : 0<a := by dsimp [a]; positivity
  let c : ℝ := (n.factorial:ℝ)/a^n
  have hc : 0≤c := by dsimp [c]; positivity
  have hEase : Integrable (fun v : ℂ ↦ (1+c)*‖densityFourierGaussian a v‖) :=
    (integrable_densityFourierGaussian ha).norm.const_mul _
  have hMeas : Continuous (fun v : ℂ ↦ ‖v‖^n*‖densityFourierGaussian b v‖) := by
    unfold densityFourierGaussian
    fun_prop
  refine hEase.mono' hMeas.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  let r := ‖v‖
  have hr : 0≤r := norm_nonneg v
  have hrn : r^n≤1+r^(2*n) := by
    rw [show 2*n=n*2 by omega,pow_mul]
    nlinarith [sq_nonneg (r^n-1)]
  have hPow : r^(2*n)≤c*Real.exp (a*r^2) := by
    have hf : 0<(n.factorial:ℝ) := by positivity
    have h := (div_le_iff₀ hf).mp (Real.pow_div_factorial_le_exp (a*r^2) (by positivity) n)
    rw [mul_pow,← pow_mul] at h
    unfold c
    rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos ha n)]
    simpa only [mul_comm] using h
  have hExp : Real.exp (-b*r^2)=Real.exp (-a*r^2)*Real.exp (-a*r^2) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [a]
    ring
  have hExpLe : Real.exp (-a*r^2)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
  have hCancel : Real.exp (a*r^2)*Real.exp (-a*r^2)=1 := by
    rw [← Real.exp_add,show a*r^2+ -a*r^2=0 by ring,Real.exp_zero]
  rw [norm_densityFourierGaussian,norm_densityFourierGaussian,Real.norm_of_nonneg (by positivity)]
  change r^n*Real.exp (-b*r^2)≤(1+c)*Real.exp (-a*r^2)
  rw [hExp,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  calc
    _ ≤ (1+r^(2*n))*Real.exp (-a*r^2) := mul_le_mul_of_nonneg_right hrn (Real.exp_pos _).le
    _ ≤ 1+c := by
      rw [add_mul,one_mul]
      refine add_le_add hExpLe ?_
      exact (mul_le_mul_of_nonneg_right hPow (Real.exp_pos _).le).trans_eq
        (by rw [mul_assoc,hCancel,mul_one])

private noncomputable def positiveFourierAverage (μ : Measure ℂ) (v : ℂ) : ℂ :=
  ∫ w, (𝐞 ⟪v,w⟫ : ℂ) ∂μ

private theorem continuous_positiveFourierAverage (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Continuous (positiveFourierAverage μ) := by
  have h (v : ℂ) : positiveFourierAverage μ v=
      VectorFourier.fourierIntegral 𝐞 μ (innerSL ℝ).toLinearMap₁₂ (fun _ : ℂ ↦ (1:ℂ)) (-v) := by
    unfold positiveFourierAverage VectorFourier.fourierIntegral
    apply integral_congr_ae
    filter_upwards with w
    change (𝐞 ⟪v,w⟫ : ℂ)=𝐞 (-⟪w,-v⟫) • (1:ℂ)
    simp [Circle.smul_def, real_inner_comm v w]
  rw [funext h]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (integrable_const (1:ℂ))).comp continuous_neg

private theorem norm_positiveFourierAverage_le (μ : Measure ℂ) (v : ℂ) :
    ‖positiveFourierAverage μ v‖≤(μ Set.univ).toReal := by
  unfold positiveFourierAverage
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [Circle.norm_coe,integral_const,smul_eq_mul,mul_one,measureReal_def]

private theorem fourier_densityFourierGaussian {σ : ℝ≥0} (hσ : 0<σ) (v : ℂ) :
    𝓕 (densityFourierGaussian (2*Real.pi^2*(σ:ℝ))) v=(circularGaussianDensityReal σ v:ℂ) := by
  unfold densityFourierGaussian
  rw [fourier_gaussian_innerProductSpace (show 0<((2*Real.pi^2*(σ:ℝ):ℝ):ℂ).re by
    rw [Complex.ofReal_re]; positivity),Complex.finrank_real_complex]
  unfold circularGaussianDensityReal
  norm_num [Complex.cpow_one]
  have hPi : (Real.pi:ℂ)≠0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hs : (((σ:ℝ):ℂ))≠0 := Complex.ofReal_ne_zero.mpr (by exact_mod_cast hσ.ne')
  congr 1
  · field_simp [hPi,hs]
  · congr 1
    field_simp [hPi,hs]

set_option maxHeartbeats 1200000 in
private theorem fourier_densityFourierGaussian_mul_average (μ : Measure ℂ) [IsFiniteMeasure μ]
    (b : ℝ) (hb : 0<b) (z : ℂ) :
    𝓕 (fun v ↦ densityFourierGaussian b v*positiveFourierAverage μ v) z=
      ∫ w,𝓕 (densityFourierGaussian b) (z-w) ∂μ := by
  let G := densityFourierGaussian b
  let K (p : ℂ × ℂ) := (𝐞 (-⟪p.1,z-p.2⟫) : ℂ)*G p.1
  have hGK : Integrable G := integrable_densityFourierGaussian hb
  have hK : Continuous K := by
    unfold K G densityFourierGaussian
    have h : Continuous (fun p : ℂ × ℂ ↦ -⟪p.1,z-p.2⟫) :=
      (continuous_fst.inner (continuous_const.sub continuous_snd)).neg
    exact (continuous_subtype_val.comp (Real.continuous_fourierChar.comp h)).mul (by fun_prop)
  have hNorm (p : ℂ × ℂ) : ‖K p‖=‖G p.1‖ := by
    simp only [K,norm_mul,Circle.norm_coe,one_mul]
  have hInt : Integrable K ((volume : Measure ℂ).prod μ) := by
    apply (integrable_prod_iff hK.aestronglyMeasurable).mpr
    constructor
    · exact ae_of_all _ fun v ↦ Integrable.of_bound
        ((hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ‖G v‖
        (ae_of_all _ fun w ↦ (hNorm (v,w)).le)
    · simp_rw [hNorm,integral_const,smul_eq_mul]
      exact hGK.norm.const_mul _
  have hInner (v : ℂ) :
      (𝐞 (-⟪v,z⟫)) • (G v*positiveFourierAverage μ v)=∫ w,K (v,w) ∂μ := by
    unfold positiveFourierAverage
    change (𝐞 (-⟪v,z⟫) : ℂ)*(G v*∫ w,(𝐞 ⟪v,w⟫ : ℂ) ∂μ)=_
    rw [← mul_assoc,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    change ((𝐞 (-⟪v,z⟫) : ℂ)*G v)*(𝐞 ⟪v,w⟫ : ℂ)=(𝐞 (-⟪v,z-w⟫) : ℂ)*G v
    rw [mul_right_comm,← Circle.coe_mul,← Real.fourierChar.map_add_eq_mul,
      inner_sub_right,neg_sub,sub_eq_add_neg,add_comm (-⟪v,z⟫)]
  rw [Real.fourier_eq]
  change (∫ v,(𝐞 (-⟪v,z⟫)) • (G v*positiveFourierAverage μ v))=_
  simp_rw [hInner]
  rw [← integral_prod _ hInt,integral_prod_symm _ hInt]
  rfl

set_option maxHeartbeats 900000 in
/-- Gaussian convolution against a finite measure on the complex plane is smooth. -/
theorem contDiff_circularGaussian_average (μ : Measure ℂ) [IsFiniteMeasure μ]
    {σ : ℝ≥0} (hσ : 0<σ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ ∫ w,circularGaussianDensityReal σ (z-w) ∂μ) := by
  let b : ℝ := 2*Real.pi^2*(σ:ℝ)
  have hb : 0<b := by dsimp [b]; positivity
  let f (v : ℂ) := densityFourierGaussian b v*positiveFourierAverage μ v
  have hf : Continuous f := by
    apply Continuous.mul _ (continuous_positiveFourierAverage μ)
    unfold densityFourierGaussian
    fun_prop
  have hM (n : ℕ) : Integrable (fun v : ℂ ↦ ‖v‖^n*‖f v‖) := by
    refine ((integrable_pow_norm_densityFourierGaussian hb n).const_mul (μ Set.univ).toReal).mono'
      ((continuous_norm.pow n).mul hf.norm).aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    unfold f
    rw [norm_mul,← mul_assoc,mul_comm _ (‖v‖^n*‖densityFourierGaussian b v‖)]
    exact mul_le_mul_of_nonneg_left (norm_positiveFourierAverage_le μ v) (by positivity)
  have hSmooth : ContDiff ℝ (⊤ : ℕ∞) (𝓕 f) :=
    VectorFourier.contDiff_fourierIntegral (innerSL ℝ) (fun n _ ↦ hM n)
  have hRep (z : ℂ) : (𝓕 f z).re=∫ w,circularGaussianDensityReal σ (z-w) ∂μ := by
    unfold f
    rw [fourier_densityFourierGaussian_mul_average μ b hb z]
    simp_rw [show ∀ x,𝓕 (densityFourierGaussian b) x=(circularGaussianDensityReal σ x:ℂ) from
      fourier_densityFourierGaussian hσ]
    rw [integral_complex_ofReal,Complex.ofReal_re]
  rw [← funext hRep]
  exact Complex.reCLM.contDiff.comp hSmooth

/-- A measure translated by an independent circular Gaussian has this
pointwise density. -/
noncomputable def gaussianTranslatedDensity (μ : Measure ℂ) (σ : ℝ≥0) (z : ℂ) : ℝ≥0∞ :=
  ∫⁻ w,circularGaussianDensity σ (z-w) ∂μ

theorem gaussianTranslatedDensity_eq_ofReal (μ : Measure ℂ) [IsFiniteMeasure μ]
    {σ : ℝ≥0} (hσ : 0<σ) (z : ℂ) :
    gaussianTranslatedDensity μ σ z=ENNReal.ofReal (∫ w,circularGaussianDensityReal σ (z-w) ∂μ) := by
  let F (w : ℂ) := circularGaussianDensityReal σ (z-w)
  have hF : Continuous F := (continuous_circularGaussianDensityReal σ).comp (continuous_const.sub continuous_id)
  have hI : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable _
    (ae_of_all _ fun w ↦ by
      rw [Real.norm_of_nonneg (circularGaussianDensityReal_nonneg _ _)]
      exact circularGaussianDensityReal_le_at_zero _ _)
  unfold gaussianTranslatedDensity
  simp_rw [circularGaussianDensity_eq_ofReal hσ]
  change (∫⁻ w,ENNReal.ofReal (F w) ∂μ)=_
  exact (ofReal_integral_eq_lintegral_ofReal hI
    (ae_of_all _ fun w ↦ circularGaussianDensityReal_nonneg _ _)).symm

theorem contDiff_gaussianTranslatedDensity_toReal (μ : Measure ℂ) [IsFiniteMeasure μ]
    {σ : ℝ≥0} (hσ : 0<σ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (gaussianTranslatedDensity μ σ z).toReal) := by
  simp_rw [gaussianTranslatedDensity_eq_ofReal μ hσ,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ ↦ circularGaussianDensityReal_nonneg _ _))]
  exact contDiff_circularGaussian_average μ hσ

theorem gaussianTranslatedDensity_ne_top (μ : Measure ℂ) [IsFiniteMeasure μ]
    {σ : ℝ≥0} (hσ : 0<σ) (z : ℂ) : gaussianTranslatedDensity μ σ z≠⊤ := by
  rw [gaussianTranslatedDensity_eq_ofReal μ hσ]
  exact ENNReal.ofReal_ne_top

theorem gaussianSpectrumDensity_eq_gaussianTranslatedDensity {W ℓ : ℕ}
    (ν : Measure (BandMatrix W ℓ)) (σ : ℝ≥0) (z : ℂ) :
    gaussianSpectrumDensity ν σ z=gaussianTranslatedDensity (expectedSpectrum ν) σ z :=
  (lintegral_expectedSpectrum ν ((measurable_circularGaussianDensity σ).comp
    (measurable_const.sub measurable_id))).symm

theorem contDiff_gaussianSpectrumDensity_toReal {W ℓ : ℕ} (ν : Measure (BandMatrix W ℓ))
    [IsFiniteMeasure ν] {σ : ℝ≥0} (hσ : 0<σ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (gaussianSpectrumDensity ν σ z).toReal) := by
  simp_rw [gaussianSpectrumDensity_eq_gaussianTranslatedDensity]
  exact contDiff_gaussianTranslatedDensity_toReal (expectedSpectrum ν) hσ

theorem contDiff_finiteRingDensity_toReal {W ℓ : ℕ} (hW : 0<W) (hℓ : 0<ℓ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (finiteRingDensity W ℓ z).toReal) := by
  simp_rw [finiteRingDensity,ENNReal.toReal_mul]
  exact contDiff_const.mul (contDiff_gaussianSpectrumDensity_toReal _ (traceShiftVariance_pos hW hℓ))

theorem contDiff_finiteOpenDensity_toReal {W ℓ : ℕ} (hW : 0<W) (hℓ : 0<ℓ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ (finiteOpenDensity W ℓ z).toReal) := by
  simp_rw [finiteOpenDensity,ENNReal.toReal_mul]
  exact contDiff_const.mul (contDiff_gaussianSpectrumDensity_toReal _ (traceShiftVariance_pos hW hℓ))

end NHBandPoisson
