module

public import PeriodicBands.ComplexCenteredGaussianMoments

/-! # The exact fourth norm moment of a unit-variance complex Gaussian is 2 plus the squared pseudovariance -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem complex_gaussian_real_linear_fourth_integrable (L : CenteredUnitLaw) [IsGaussian L.law]
    (A : ℂ →L[ℝ] ℝ) : Integrable (fun z : ℂ => (A z) ^ 4) L.law := by
  have h := (IsGaussian.memLp_dual L.law A 4 (by simp)).integrable_norm_pow'
  convert h using 1
  funext z
  simp only [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]

theorem complex_gaussian_fourth_norm_moment (L : CenteredUnitLaw) [IsGaussian L.law] :
    (∫ z : ℂ, ‖z‖ ^ 4 ∂L.law) = 2 + ‖complexEntrySecondMoment L‖ ^ 2 := by
  let r := ∫ z : ℂ, z.re ^ 2 ∂L.law
  let i := ∫ z : ℂ, z.im ^ 2 ∂L.law
  let c := ∫ z : ℂ, z.re * z.im ∂L.law
  have hRe := complex_gaussian_real_linear_fourth L Complex.reCLM
  have hIm := complex_gaussian_real_linear_fourth L Complex.imCLM
  have hPlus := complex_gaussian_real_linear_fourth L (Complex.reCLM + Complex.imCLM)
  have hMinus := complex_gaussian_real_linear_fourth L (Complex.reCLM - Complex.imCLM)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    Complex.reCLM_apply, Complex.imCLM_apply] at hRe hIm hPlus hMinus
  obtain ⟨hiRe, hiIm, hiCross⟩ := centered_complex_entry_coordinate_square_integrable L
  have hiSum : Integrable (fun z : ℂ => z.re ^ 2 + z.im ^ 2) L.law := hiRe.add hiIm
  have hPlusSecond : (∫ z : ℂ, (z.re + z.im) ^ 2 ∂L.law) = r + i + 2 * c := by
    have hPoint (z : ℂ) : (z.re + z.im) ^ 2 = z.re ^ 2 + z.im ^ 2 + 2 * (z.re * z.im) := by ring
    simp_rw [hPoint]
    rw [integral_add hiSum (hiCross.const_mul 2), integral_add hiRe hiIm,
      integral_const_mul]
  have hMinusSecond : (∫ z : ℂ, (z.re - z.im) ^ 2 ∂L.law) = r + i - 2 * c := by
    have hPoint (z : ℂ) : (z.re - z.im) ^ 2 = z.re ^ 2 + z.im ^ 2 - 2 * (z.re * z.im) := by ring
    simp_rw [hPoint]
    rw [integral_sub hiSum (hiCross.const_mul 2), integral_add hiRe hiIm,
      integral_const_mul]
  rw [hPlusSecond] at hPlus
  rw [hMinusSecond] at hMinus
  have hR4 := complex_gaussian_real_linear_fourth_integrable L Complex.reCLM
  have hI4 := complex_gaussian_real_linear_fourth_integrable L Complex.imCLM
  have hP4 := complex_gaussian_real_linear_fourth_integrable L (Complex.reCLM + Complex.imCLM)
  have hM4 := complex_gaussian_real_linear_fourth_integrable L (Complex.reCLM - Complex.imCLM)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    Complex.reCLM_apply, Complex.imCLM_apply] at hR4 hI4 hP4 hM4
  have hiFirst : Integrable (fun z : ℂ => z.re ^ 4 + z.im ^ 4) L.law := hR4.add hI4
  have hiSecond : Integrable (fun z : ℂ => (z.re + z.im) ^ 4 + (z.re - z.im) ^ 4) L.law := hP4.add hM4
  have hPoint (z : ℂ) : ‖z‖ ^ 4 =
      (2 / 3 : ℝ) * (z.re ^ 4 + z.im ^ 4) + (1 / 6 : ℝ) * ((z.re + z.im) ^ 4 + (z.re - z.im) ^ 4) := by
    rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, Complex.sq_norm, Complex.normSq_apply]
    ring
  simp_rw [hPoint]
  rw [integral_add (hiFirst.const_mul _) (hiSecond.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hR4 hI4, integral_add hP4 hM4,
    hRe, hIm, hPlus, hMinus]
  obtain ⟨hr, him, hc⟩ := centered_complex_entry_coordinate_second_moments L
  change r = _ at hr
  change i = _ at him
  change c = _ at hc
  change (2 / 3 : ℝ) * (3 * r ^ 2 + 3 * i ^ 2) +
    (1 / 6 : ℝ) * (3 * (r + i + 2 * c) ^ 2 + 3 * (r + i - 2 * c) ^ 2) = _
  rw [hr, him, hc, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem complex_gaussian_fourth_norm_le_three (L : CenteredUnitLaw) [IsGaussian L.law] :
    (∫ z : ℂ, ‖z‖ ^ 4 ∂L.law) ≤ 3 := by
  rw [complex_gaussian_fourth_norm_moment]
  have h := complex_entry_second_moment_norm_le_one L
  nlinarith [norm_nonneg (complexEntrySecondMoment L)]

end PeriodicBands
