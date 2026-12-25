module

public import PeriodicBands.ComplexEntryMatchingGaussian

/-! # The exact Gaussian match preserves all real and imaginary second moments -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem centered_complex_entry_coordinate_square_integrable (L : CenteredUnitLaw) :
    Integrable (fun z : ℂ => z.re ^ 2) L.law ∧ Integrable (fun z : ℂ => z.im ^ 2) L.law ∧
      Integrable (fun z : ℂ => z.re * z.im) L.law := by
  have hRe : MemLp (fun z : ℂ => z.re) 2 L.law := by simpa only [RCLike.re_eq_complex_re] using L.memLp.re
  have hIm : MemLp (fun z : ℂ => z.im) 2 L.law := by simpa only [RCLike.im_eq_complex_im] using L.memLp.im
  exact ⟨(hRe.integrable_mul hRe).congr (ae_of_all _ (fun z => (pow_two z.re).symm)),
    (hIm.integrable_mul hIm).congr (ae_of_all _ (fun z => (pow_two z.im).symm)), hRe.integrable_mul hIm⟩

theorem centered_complex_entry_coordinate_second_moments (L : CenteredUnitLaw) :
    (∫ z : ℂ, z.re ^ 2 ∂L.law) = (1 + (complexEntrySecondMoment L).re) / 2 ∧
    (∫ z : ℂ, z.im ^ 2 ∂L.law) = (1 - (complexEntrySecondMoment L).re) / 2 ∧
    (∫ z : ℂ, z.re * z.im ∂L.law) = (complexEntrySecondMoment L).im / 2 := by
  obtain ⟨hRe, hIm, hCross⟩ := centered_complex_entry_coordinate_square_integrable L
  have hSum : (∫ z : ℂ, z.re ^ 2 ∂L.law) + (∫ z : ℂ, z.im ^ 2 ∂L.law) = 1 := by
    rw [← integral_add hRe hIm]
    have hPoint (z : ℂ) : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    simpa only [hPoint] using L.variance
  have hReMoment : (∫ z : ℂ, (z ^ 2).re ∂L.law) = (complexEntrySecondMoment L).re := by
    simpa only [RCLike.re_eq_complex_re, complexEntrySecondMoment] using integral_re (centered_complex_entry_square_integrable L)
  have hRePoint (z : ℂ) : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by simp [pow_two, Complex.mul_re]
  simp_rw [hRePoint] at hReMoment
  rw [integral_sub hRe hIm] at hReMoment
  have hImMoment : (∫ z : ℂ, (z ^ 2).im ∂L.law) = (complexEntrySecondMoment L).im := by
    simpa only [RCLike.im_eq_complex_im, complexEntrySecondMoment] using integral_im (centered_complex_entry_square_integrable L)
  have hImPoint (z : ℂ) : (z ^ 2).im = 2 * (z.re * z.im) := by simp only [pow_two, Complex.mul_im]; ring
  simp_rw [hImPoint] at hImMoment
  rw [integral_const_mul] at hImMoment
  exact ⟨by linarith, by linarith, by linarith⟩

theorem matching_complex_gaussian_coordinate_moments (L : CenteredUnitLaw) :
    (∫ z : ℂ, z.re ^ 2 ∂(matchingComplexGaussianLaw L).law) = (∫ z : ℂ, z.re ^ 2 ∂L.law) ∧
    (∫ z : ℂ, z.im ^ 2 ∂(matchingComplexGaussianLaw L).law) = (∫ z : ℂ, z.im ^ 2 ∂L.law) ∧
    (∫ z : ℂ, z.re * z.im ∂(matchingComplexGaussianLaw L).law) = (∫ z : ℂ, z.re * z.im ∂L.law) := by
  have hOriginal := centered_complex_entry_coordinate_second_moments L
  have hGaussian := centered_complex_entry_coordinate_second_moments (matchingComplexGaussianLaw L)
  rw [matching_complex_gaussian_second_moment] at hGaussian
  exact ⟨hGaussian.1.trans hOriginal.1.symm, hGaussian.2.1.trans hOriginal.2.1.symm,
    hGaussian.2.2.trans hOriginal.2.2.symm⟩

end PeriodicBands
