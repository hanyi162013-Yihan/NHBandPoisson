module

public import NHBandPoisson.GaussianLipschitzExponentialMoment
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.MeasureTheory.Integral.IntervalAverage

/-! Rotation of two independent centered Gaussians bounds the exponential
moment of a centered function by an exponential moment of its derivative. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Interval ProbabilityTheory

namespace NHBandPoisson

private theorem integral_exp_centered_le_integral_prod {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {M : ℝ} (hB : ∀ x, |f x| ≤ M) (t : ℝ) :
    (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ) ≤
      ∫ p : X × X, Real.exp (t * (f p.2 - f p.1)) ∂μ.prod μ := by
  let m := ∫ x, f x ∂μ
  let F (p : X × X) := Real.exp (t * (f p.2 - f p.1))
  have hfi : Integrable f μ := integrable_of_measurable_abs_le hf hB
  have hD (x y : X) : |t * (f y - f x)| ≤ |t| * (2 * M) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hB x, hB y])) (abs_nonneg _)
  have hFi : Integrable F (μ.prod μ) :=
    integrable_exp_of_measurable_abs_le (((hf.comp measurable_snd).sub
      (hf.comp measurable_fst)).const_mul t) (fun p ↦ hD p.1 p.2)
  have hX : Integrable (fun x ↦ Real.exp (t * (f x - m))) μ :=
    integrable_exp_of_measurable_abs_le ((hf.sub_const m).const_mul t) fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hB x) le_rfl)) (abs_nonneg _)
  have hJ (x : X) : Real.exp (t * (f x - m)) ≤ ∫ y, F (y, x) ∂μ := by
    let d (y : X) := t * (f x - f y)
    have hd : Measurable d := (measurable_const.sub hf).const_mul t
    have he : (∫ y, d y ∂μ) = t * (f x - m) := by
      unfold d m
      rw [integral_const_mul, integral_sub (integrable_const _) hfi, integral_const]
      simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ ↦ mem_univ _) (integrable_of_measurable_abs_le (μ := μ) hd (fun y ↦ hD y x))
      (integrable_exp_of_measurable_abs_le (μ := μ) hd (fun y ↦ hD y x))
    rwa [he] at h
  exact (integral_mono hX hFi.integral_prod_right hJ).trans_eq (integral_prod_symm F hFi).symm

theorem integral_exp_centered_gaussian_le_integral_exp_fderiv_sq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] {μ : Measure E} [IsGaussian μ]
    (hμ : μ[id] = 0) {f : E → ℝ} (hf : ContDiff ℝ 1 f) {M C : ℝ} (hB : ∀ x, |f x| ≤ M)
    (hL : ∀ L : E →L[ℝ] ℝ, Integrable (fun y ↦ Real.exp (L y)) μ ∧
      (∫ y, Real.exp (L y) ∂μ) ≤ Real.exp (C * ‖L‖ ^ 2)) (t : ℝ)
    (hI : Integrable (fun x ↦ Real.exp (C * (Real.pi / 2 * t) ^ 2 * ‖fderiv ℝ f x‖ ^ 2)) μ) :
    (∫ x, Real.exp (t * (f x - ∫ y, f y ∂μ)) ∂μ) ≤
      ∫ x, Real.exp (C * (Real.pi / 2 * t) ^ 2 * ‖fderiv ℝ f x‖ ^ 2) ∂μ := by
  let a := Real.pi / 2
  have ha : 0 < a := by unfold a; positivity [Real.pi_pos]
  let U := Ioc (0 : ℝ) a
  let ν : Measure ℝ := volume.restrict U
  let F (p : E × E) := Real.exp (t * (f p.2 - f p.1))
  let L (x : E) : E →L[ℝ] ℝ := (a * t) • fderiv ℝ f x
  let G (p : E × E) := Real.exp (L p.1 p.2)
  let R (θ : ℝ) := ContinuousLinearMap.rotation (E := E) θ
  let H (θ : ℝ) (p : E × E) := G (R θ p)
  let J (x : E) := Real.exp (C * (a * t) ^ 2 * ‖fderiv ℝ f x‖ ^ 2)
  have hfM : Measurable f := hf.continuous.measurable
  have hF : Integrable F (μ.prod μ) :=
    integrable_exp_of_measurable_abs_le (M := |t| * (2 * M)) (((hfM.comp measurable_snd).sub
      (hfM.comp measurable_fst)).const_mul t) fun p ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith only [hB p.1, hB p.2])) (abs_nonneg _)
  have hL' : Continuous L := (hf.continuous_fderiv (by norm_num)).const_smul (a * t)
  have hG : Continuous G := Real.continuous_exp.comp ((hL'.comp continuous_fst).clm_apply continuous_snd)
  have hR : Continuous (fun p : ℝ × (E × E) ↦ R p.1 p.2) := by
    simp only [R, ContinuousLinearMap.rotation_apply]
    fun_prop
  have hH : Measurable (fun p : ℝ × (E × E) ↦ ENNReal.ofReal (H p.1 p.2)) :=
    (hG.comp hR).measurable.ennreal_ofReal
  have hAvg (p : E × E) : F p ≤ a⁻¹ * ∫ θ, H θ p ∂ν := by
    let X (θ : ℝ) := (R θ p).1
    let Y (θ : ℝ) := (R θ p).2
    let D (θ : ℝ) := L (X θ) (Y θ)
    have hX : Continuous X := by simp only [X, R, ContinuousLinearMap.rotation_apply]; fun_prop
    have hY : Continuous Y := by simp only [Y, R, ContinuousLinearMap.rotation_apply]; fun_prop
    have hD : Continuous D := (hL'.comp hX).clm_apply hY
    have hDeriv (θ : ℝ) : HasDerivAt (fun θ ↦ (a * t) * f (X θ)) (D θ) θ := by
      have h := ((Real.hasDerivAt_cos θ).smul_const p.1).add ((Real.hasDerivAt_sin θ).smul_const p.2)
      have hX' : HasDerivAt X (Y θ) θ := by
        simpa only [X, Y, R, ContinuousLinearMap.rotation_apply, Pi.add_def] using h
      exact (((hf.differentiable (by norm_num) (X θ)).hasFDerivAt.comp_hasDerivAt θ hX').const_mul (a * t))
    have hSub : (∫ θ in 0..a, D θ) = (a * t) * (f p.2 - f p.1) := by
      have h := intervalIntegral.integral_deriv_eq_sub' (a := 0) (b := a) (fun θ ↦ (a * t) * f (X θ))
        (funext fun θ ↦ (hDeriv θ).deriv)
        (fun θ _ ↦ (hDeriv θ).differentiableAt) hD.continuousOn
      have hX₀ : X 0 = p.1 := by simp [X, R, ContinuousLinearMap.rotation_apply]
      have hXa : X a = p.2 := by simp [X, R, a, ContinuousLinearMap.rotation_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
      rw [hX₀, hXa] at h
      exact h.trans (by ring)
    have hU : volume U = ENNReal.ofReal a := by simp [U, Real.volume_Ioc]
    have hUint (g : ℝ → ℝ) (hg : Continuous g) : IntegrableOn g U :=
      (hg.integrableOn_Icc (a := (0 : ℝ)) (b := a)).mono_set Ioc_subset_Icc_self
    have hJ := convexOn_exp.map_set_average_le Real.continuous_exp.continuousOn isClosed_univ
      (by rw [hU]; exact (ENNReal.ofReal_pos.mpr ha).ne') (by rw [hU]; exact ENNReal.ofReal_ne_top)
      (ae_of_all (volume.restrict U) fun _ ↦ mem_univ _) (hUint D hD) (hUint _ (Real.continuous_exp.comp hD))
    have hAvgD : (⨍ θ in U, D θ) = t * (f p.2 - f p.1) := by
      rw [setAverage_eq, show volume.real U = a by simp [Measure.real, hU, ENNReal.toReal_ofReal ha.le], smul_eq_mul]
      change a⁻¹ * (∫ θ in U, D θ) = _
      rw [← intervalIntegral.integral_of_le ha.le, hSub]
      field_simp [ha.ne']
    have hAvgH : (⨍ θ in U, Real.exp (D θ)) = a⁻¹ * ∫ θ, H θ p ∂ν := by
      rw [setAverage_eq, show volume.real U = a by simp [Measure.real, hU, ENNReal.toReal_ofReal ha.le], smul_eq_mul]
    rw [hAvgD, hAvgH] at hJ
    exact hJ
  have hν : ν univ = ENNReal.ofReal a := by simp [ν, U, Measure.restrict_apply, Real.volume_Ioc]
  have hSet (p : E × E) :
      ENNReal.ofReal (F p) ≤ ENNReal.ofReal a⁻¹ * ∫⁻ θ, ENNReal.ofReal (H θ p) ∂ν := by
    have hC : Continuous (fun θ ↦ H θ p) := by
      unfold H G R L
      simp only [ContinuousLinearMap.rotation_apply]
      fun_prop
    have hh : Integrable (fun θ ↦ H θ p) ν :=
      (hC.integrableOn_Icc (a := (0 : ℝ)) (b := a)).mono_set Ioc_subset_Icc_self
    exact (ENNReal.ofReal_le_ofReal (hAvg p)).trans_eq (by
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
        ofReal_integral_eq_lintegral_ofReal hh (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)])
  have hRot (θ : ℝ) : (∫⁻ p, ENNReal.ofReal (H θ p) ∂μ.prod μ) =
      ∫⁻ p, ENNReal.ofReal (G p) ∂μ.prod μ := by
    change (∫⁻ p, ENNReal.ofReal (G (R θ p)) ∂μ.prod μ) = _
    rw [← lintegral_map hG.measurable.ennreal_ofReal (R θ).continuous.measurable,
      IsGaussian.map_rotation_eq_self hμ θ]
  have hGle : (∫⁻ p, ENNReal.ofReal (G p) ∂μ.prod μ) ≤ ENNReal.ofReal (∫ x, J x ∂μ) := by
    rw [lintegral_prod _ hG.measurable.ennreal_ofReal.aemeasurable,
      ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    refine lintegral_mono fun x ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hL (L x)).1 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    refine (hL (L x)).2.trans_eq ?_
    unfold L
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    congr 1
    unfold a
    ring
  have hFle : (∫⁻ p, ENNReal.ofReal (F p) ∂μ.prod μ) ≤ ENNReal.ofReal (∫ x, J x ∂μ) := by
    calc
      _ ≤ ∫⁻ p, ENNReal.ofReal a⁻¹ * ∫⁻ θ, ENNReal.ofReal (H θ p) ∂ν ∂μ.prod μ := lintegral_mono hSet
      _ = ENNReal.ofReal a⁻¹ * ∫⁻ p, ∫⁻ θ, ENNReal.ofReal (H θ p) ∂ν ∂μ.prod μ := by
        rw [lintegral_const_mul _ hH.lintegral_prod_left']
      _ = ENNReal.ofReal a⁻¹ * ∫⁻ θ, ∫⁻ p, ENNReal.ofReal (H θ p) ∂μ.prod μ ∂ν := by
        rw [← lintegral_prod_symm' _ hH, lintegral_prod _ hH.aemeasurable]
      _ ≤ ENNReal.ofReal a⁻¹ * ∫⁻ _θ, ENNReal.ofReal (∫ x, J x ∂μ) ∂ν :=
        mul_le_mul_of_nonneg_left (lintegral_mono fun θ ↦ (hRot θ).le.trans hGle) bot_le
      _ = _ := by
        rw [lintegral_const, hν, mul_comm (ENNReal.ofReal (∫ x, J x ∂μ)), ← mul_assoc,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le), inv_mul_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal hF (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)] at hFle
  exact (integral_exp_centered_le_integral_prod hfM hB t).trans
    ((ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ (Real.exp_pos _).le)).mp hFle)

end NHBandPoisson
