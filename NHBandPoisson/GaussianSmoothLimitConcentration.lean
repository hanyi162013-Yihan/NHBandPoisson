module

public import NHBandPoisson.GaussianGradientExponentialMoment

/-! Rotation concentration passes to pointwise limits of smooth
approximations with a common gradient bound and linear growth. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {μ : Measure E} [IsGaussian μ]

theorem integrable_gaussian_exp_mul_norm (a : ℝ) :
    Integrable (fun x : E ↦ Real.exp (a*‖x‖)) μ := by
  obtain ⟨b,hb,hI⟩ := IsGaussian.exists_integrable_exp_sq μ
  let c := a^2/(4*b)
  refine (hI.const_mul (Real.exp c)).mono'
    (Real.continuous_exp.comp (continuous_norm.const_mul a)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _),← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h : c+b*‖x‖^2-a*‖x‖=(2*b*‖x‖-a)^2/(4*b) := by
    unfold c
    field_simp
    ring
  exact sub_nonneg.mp (h ▸ (div_nonneg (sq_nonneg _) (by positivity)))

theorem integral_exp_centered_gaussian_le_of_smooth_limit
    (hμ : μ[id]=0)
    {C R A B : ℝ} (hC : 0≤C) (_hR : 0≤R)
    (hLin : ∀ L : E →L[ℝ] ℝ, Integrable (fun y ↦ Real.exp (L y)) μ ∧
      (∫ y, Real.exp (L y) ∂μ)≤Real.exp (C*‖L‖^2))
    (f : ℕ → E → ℝ) (F : E → ℝ)
    (hSmooth : ∀ n, ContDiff ℝ 1 (f n))
    (hBound : ∀ n, ∃ M : ℝ, ∀ x, |f n x|≤M)
    (hGrad : ∀ n x, ‖fderiv ℝ (f n) x‖≤R)
    (hGrowth : ∀ n x, |f n x|≤A+B*‖x‖)
    (hLimit : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x))) (t : ℝ) :
    (∫ x, Real.exp (t*(F x-∫ y, F y ∂μ)) ∂μ)≤Real.exp (C*(Real.pi/2*t)^2*R^2) := by
  let J (n : ℕ) (x : E) := Real.exp (C*(Real.pi/2*t)^2*‖fderiv ℝ (f n) x‖^2)
  let K := Real.exp (C*(Real.pi/2*t)^2*R^2)
  have hJ (n : ℕ) (x : E) : J n x≤K :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hGrad n x) 2) (by positivity))
  have hJI (n : ℕ) : Integrable (J n) μ := (integrable_const K).mono'
    (Real.continuous_exp.comp (((hSmooth n).continuous_fderiv (by norm_num)).norm.pow 2
      |>.const_mul _)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hJ n x)
  have hEach (n : ℕ) :
      (∫ x, Real.exp (t*(f n x-∫ y, f n y ∂μ)) ∂μ)≤K := by
    obtain ⟨M,hM⟩ := hBound n
    refine (integral_exp_centered_gaussian_le_integral_exp_fderiv_sq hμ
      (hSmooth n) hM hLin t (hJI n)).trans ?_
    exact (integral_mono (hJI n) (integrable_const K) (hJ n)).trans_eq (by simp)
  have hNorm : Integrable (fun x : E ↦ ‖x‖) μ := IsGaussian.integrable_id.norm
  have hMean : Tendsto (fun n ↦ ∫ y, f n y ∂μ) atTop (𝓝 (∫ y, F y ∂μ)) :=
    tendsto_integral_of_dominated_convergence (μ:=μ) (fun x ↦ A+B*‖x‖)
      (fun n ↦ (hSmooth n).continuous.aestronglyMeasurable)
      ((integrable_const A).add (hNorm.const_mul B))
      (fun n ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hGrowth n x)
      (ae_of_all _ hLimit)
  have hDom : Integrable (fun x : E ↦ Real.exp (|t| *(A+B*‖x‖))) μ := by
    simp_rw [mul_add,Real.exp_add,← mul_assoc]
    exact (integrable_gaussian_exp_mul_norm (|t| *B)).const_mul _
  have hExp : Tendsto (fun n ↦ ∫ x, Real.exp (t*f n x) ∂μ) atTop
      (𝓝 (∫ x, Real.exp (t*F x) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (μ:=μ) (fun x ↦ Real.exp (|t| *(A+B*‖x‖)))
      (fun n ↦ (Real.continuous_exp.comp ((hSmooth n).continuous.const_mul t)).aestronglyMeasurable)
      hDom
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        apply Real.exp_le_exp.mpr
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hGrowth n x) (abs_nonneg _))
      (ae_of_all _ fun x ↦ Real.continuous_exp.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul (hLimit x)))
  have hFactor (g : E → ℝ) :
      (∫ x, Real.exp (t*(g x-∫ y, g y ∂μ)) ∂μ)=
        Real.exp (-t*(∫ y, g y ∂μ))*(∫ x, Real.exp (t*g x) ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by
      dsimp only
      rw [← Real.exp_add]
      congr 1
      ring
  simp_rw [hFactor] at hEach ⊢
  have hCenter : Tendsto (fun n ↦ Real.exp (-t*(∫ y, f n y ∂μ))) atTop
      (𝓝 (Real.exp (-t*(∫ y, F y ∂μ)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul hMean)
  exact le_of_tendsto (hCenter.mul hExp) (Eventually.of_forall hEach)

end NHBandPoisson
