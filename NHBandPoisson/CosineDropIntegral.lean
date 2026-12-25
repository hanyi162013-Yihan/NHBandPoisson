module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The cosine increment kernel has exact integral π|a|/2
against the inverse square on the positive half-line. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem integrableOn_and_integral_exp_cos_Ioi (a : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s*t)*Real.cos (a*t)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, Real.exp (-s*t)*Real.cos (a*t)) = s/(s^2+a^2) := by
  let z : ℂ := -(s:ℂ)+(a:ℂ)*Complex.I
  have hz : z.re = -s := by simp [z]
  have hi : z.im = a := by simp [z]
  have hZ : z.re < 0 := hz ▸ neg_lt_zero.mpr hs
  have hExp : IntegrableOn (fun t : ℝ ↦ Complex.exp (z*t)) (Ioi 0) :=
    integrableOn_exp_mul_complex_Ioi hZ 0
  have hRe (t : ℝ) : (Complex.exp (z*t)).re = Real.exp (-s*t)*Real.cos (a*t) := by
    rw [Complex.exp_re,Complex.mul_re,Complex.mul_im]
    simp [hz,hi]
  have he : (fun t : ℝ ↦ RCLike.re (Complex.exp (z*t))) =
      fun t ↦ Real.exp (-s*t)*Real.cos (a*t) := funext hRe
  rw [← he]
  refine ⟨hExp.re,?_⟩
  rw [integral_re hExp,integral_exp_mul_complex_Ioi hZ 0]
  change (-Complex.exp (z*(0:ℂ))/z).re = _
  simp [Complex.div_re,Complex.normSq_apply,hz,hi,add_comm,pow_two]

theorem integrableOn_and_integral_exp_cosineDrop_Ioi (a : ℝ) {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s*t)*(1-Real.cos (a*t))) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, Real.exp (-s*t)*(1-Real.cos (a*t))) = a^2/(s*(s^2+a^2)) := by
  obtain ⟨hI,h⟩ := integrableOn_and_integral_exp_cos_Ioi a hs
  have hE := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
  simp only [mul_sub,mul_one]
  refine ⟨hE.sub hI,?_⟩
  rw [integral_sub hE hI,integral_exp_mul_Ioi (neg_lt_zero.mpr hs),h]
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
  have hP : 0 < s^2+a^2 := by positivity
  field_simp [hs.ne',hP.ne']
  ring

theorem integrableOn_and_integral_mul_exp_neg_mul_Ioi (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ s*Real.exp (-s*t)) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, s*Real.exp (-s*t)) = (t^2)⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := t) (by norm_num) ht
  have h₂ : Real.Gamma 2 = 1 := by simp
  simp only [h₂,mul_one,one_div,show (2:ℝ)-1 = 1 by norm_num,Real.rpow_one,Real.rpow_two,inv_pow] at h
  have he : (∫ s : ℝ in Ioi 0, s*Real.exp (-s*t)) = (t^2)⁻¹ := by
    simpa only [← neg_mul, mul_comm t] using h
  refine ⟨?_,he⟩
  by_contra! hI
  rw [IntegrableOn] at hI
  rw [integral_undef hI] at he
  exact (inv_pos.mpr (sq_pos_of_pos ht)).ne' he.symm

theorem integrableOn_and_integral_div_add_sq_Ioi (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun s : ℝ ↦ a^2/(s^2+a^2)) (Ioi 0) ∧
      (∫ s : ℝ in Ioi 0, a^2/(s^2+a^2)) = a*(Real.pi/2) := by
  let g (u : ℝ) := (1+u^2)⁻¹
  have hEq (s : ℝ) : a^2/(s^2+a^2) = g (a⁻¹*s) := by
    dsimp [g]
    have hP : 0 < s^2+a^2 := by positivity
    have hQ : 0 < 1+(a⁻¹*s)^2 := by positivity
    field_simp [ha.ne',hP.ne',hQ.ne']
    ring
  simp_rw [hEq]
  refine ⟨(integrableOn_Ioi_comp_mul_left_iff g 0 (inv_pos.mpr ha)).mpr
    (by simpa only [mul_zero] using integrable_inv_one_add_sq.integrableOn),?_⟩
  rw [integral_comp_mul_left_Ioi g 0 (inv_pos.mpr ha),inv_inv,mul_zero]
  unfold g
  rw [integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero,smul_eq_mul]

theorem integrableOn_and_integral_cosineDrop_div_sq_Ioi (a : ℝ) :
    IntegrableOn (fun t : ℝ ↦ (1-Real.cos (a*t))/t^2) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (1-Real.cos (a*t))/t^2) = |a| *(Real.pi/2) := by
  by_cases hZero : a = 0
  · subst a
    simp
  let μ := volume.restrict (Ioi (0:ℝ))
  let F (t : ℝ) := (1-Real.cos (a*t))/t^2
  let J (s : ℝ) := a^2/(s^2+a^2)
  let G (p : ℝ × ℝ) := ENNReal.ofReal (p.1*Real.exp (-p.1*p.2)*(1-Real.cos (a*p.2)))
  have hG : Measurable G := by unfold G; fun_prop
  have hPos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  have h₁ : ∀ᵐ t ∂μ, (∫⁻ s, G (s,t) ∂μ) = ENNReal.ofReal (F t) := by
    filter_upwards [hPos] with t ht
    obtain ⟨hI,h⟩ := integrableOn_and_integral_mul_exp_neg_mul_Ioi t ht
    have hNN : ∀ᵐ s ∂μ, 0 ≤ s*Real.exp (-s*t)*(1-Real.cos (a*t)) :=
      hPos.mono fun _ hs ↦ mul_nonneg (mul_nonneg hs.le (Real.exp_nonneg _))
        (sub_nonneg.mpr (Real.cos_le_one _))
    unfold G F
    rw [← ofReal_integral_eq_lintegral_ofReal (hI.mul_const _) hNN,integral_mul_const,h]
    rw [div_eq_mul_inv,mul_comm]
  have h₂ : ∀ᵐ s ∂μ, (∫⁻ t, G (s,t) ∂μ) = ENNReal.ofReal (J s) := by
    filter_upwards [hPos] with s hs
    obtain ⟨hI,h⟩ := integrableOn_and_integral_exp_cosineDrop_Ioi a hs
    have hNN : ∀ᵐ t ∂μ, 0 ≤ s*(Real.exp (-s*t)*(1-Real.cos (a*t))) := ae_of_all _ fun _ ↦
      mul_nonneg hs.le (mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _)))
    simp only [G,mul_assoc]
    rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul s) hNN,integral_const_mul,h]
    unfold J
    have hP : 0 < s^2+a^2 := by positivity
    congr 1
    field_simp [hs.ne',hP.ne']
  obtain ⟨hJ,hVal⟩ := integrableOn_and_integral_div_add_sq_Ioi |a| (abs_pos.mpr hZero)
  simp only [sq_abs] at hJ hVal
  have hJE : (∫⁻ s, ENNReal.ofReal (J s) ∂μ) = ENNReal.ofReal (|a| *(Real.pi/2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hJ
      (ae_of_all _ fun s ↦ div_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))), hVal]
  have hF : (∫⁻ t, ENNReal.ofReal (F t) ∂μ) = ENNReal.ofReal (|a| *(Real.pi/2)) := by
    calc
      _ = ∫⁻ t, (∫⁻ s, G (s,t) ∂μ) ∂μ := (lintegral_congr_ae h₁).symm
      _ = ∫⁻ s, (∫⁻ t, G (s,t) ∂μ) ∂μ := by
        apply lintegral_lintegral_swap
        exact (hG.comp measurable_swap).aemeasurable
      _ = _ := (lintegral_congr_ae h₂).trans hJE
  have hF₀ : 0 ≤ᵐ[μ] F := ae_of_all _ fun t ↦
    div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg _)
  have hFI : Integrable F μ := by
    refine ⟨(show Measurable F by unfold F; fun_prop).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm,lintegral_enorm_of_ae_nonneg hF₀,hF]
    exact ENNReal.ofReal_lt_top
  refine ⟨hFI,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hFI hF₀] at hF
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hF₀) (by positivity)).mp hF

end NHBandPoisson
