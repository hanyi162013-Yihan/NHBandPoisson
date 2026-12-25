module

public import PeriodicBands.ComplexEntryCoordinateCovariance

/-! # Exact quadratic real Taylor moments require the full complex second moment -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem complex_entry_coordinate_first_moments (L : CenteredUnitLaw) :
    Integrable (fun z : ℂ => z.re) L.law ∧ Integrable (fun z : ℂ => z.im) L.law ∧
      (∫ z : ℂ, z.re ∂L.law) = 0 ∧ (∫ z : ℂ, z.im ∂L.law) = 0 := by
  have hi : Integrable (fun z : ℂ => z) L.law := L.memLp.integrable (by norm_num)
  have hr : Integrable (fun z : ℂ => z.re) L.law := by
    simpa only [RCLike.re_eq_complex_re] using hi.re
  have him : Integrable (fun z : ℂ => z.im) L.law := by
    simpa only [RCLike.im_eq_complex_im] using hi.im
  refine ⟨hr, him, ?_, ?_⟩
  · have h := integral_re hi
    simpa only [RCLike.re_eq_complex_re, L.centered, Complex.zero_re] using h
  · have h := integral_im hi
    simpa only [RCLike.im_eq_complex_im, L.centered, Complex.zero_im] using h

def complexRealQuadratic (c a b d e f : ℝ) (z : ℂ) : ℝ :=
  c + a * z.re + b * z.im + d * z.re ^ 2 + e * (z.re * z.im) + f * z.im ^ 2

theorem complex_real_quadratic_integrable (L : CenteredUnitLaw) (c a b d e f : ℝ) :
    Integrable (complexRealQuadratic c a b d e f) L.law := by
  obtain ⟨hr, hi, _, _⟩ := complex_entry_coordinate_first_moments L
  obtain ⟨hrr, hii, hri⟩ := centered_complex_entry_coordinate_square_integrable L
  exact (((((integrable_const c).add (hr.const_mul a)).add (hi.const_mul b)).add
    (hrr.const_mul d)).add (hri.const_mul e)).add (hii.const_mul f)

theorem complex_real_quadratic_expectation (L : CenteredUnitLaw) (c a b d e f : ℝ) :
    (∫ z, complexRealQuadratic c a b d e f z ∂L.law) =
      c + d * (1 + (complexEntrySecondMoment L).re) / 2 +
        e * (complexEntrySecondMoment L).im / 2 + f * (1 - (complexEntrySecondMoment L).re) / 2 := by
  obtain ⟨hr, hi, hmr, hmi⟩ := complex_entry_coordinate_first_moments L
  obtain ⟨hrr, hii, hri⟩ := centered_complex_entry_coordinate_square_integrable L
  have h0 : Integrable (fun _ : ℂ => c) L.law := integrable_const c
  have h1 : Integrable (fun z : ℂ => c + a * z.re) L.law := h0.add (hr.const_mul a)
  have h2 : Integrable (fun z : ℂ => c + a * z.re + b * z.im) L.law := h1.add (hi.const_mul b)
  have h3 : Integrable (fun z : ℂ => c + a * z.re + b * z.im + d * z.re ^ 2) L.law := h2.add (hrr.const_mul d)
  have h4 : Integrable (fun z : ℂ => c + a * z.re + b * z.im + d * z.re ^ 2 + e * (z.re * z.im)) L.law := h3.add (hri.const_mul e)
  unfold complexRealQuadratic
  rw [integral_add h4 (hii.const_mul f), integral_add h3 (hri.const_mul e),
    integral_add h2 (hrr.const_mul d), integral_add h1 (hi.const_mul b),
    integral_add h0 (hr.const_mul a)]
  simp only [integral_const_mul, integral_const, probReal_univ, one_smul, hmr, hmi,
    (centered_complex_entry_coordinate_second_moments L).1,
    (centered_complex_entry_coordinate_second_moments L).2.1,
    (centered_complex_entry_coordinate_second_moments L).2.2]
  ring

theorem complex_real_quadratic_moment_matching (L G : CenteredUnitLaw)
    (hSecond : complexEntrySecondMoment L = complexEntrySecondMoment G) (c a b d e f : ℝ) :
    (∫ z, complexRealQuadratic c a b d e f z ∂L.law) =
      ∫ z, complexRealQuadratic c a b d e f z ∂G.law := by
  rw [complex_real_quadratic_expectation, complex_real_quadratic_expectation, hSecond]

theorem matching_complex_gaussian_quadratic_expectation (L : CenteredUnitLaw) (c a b d e f : ℝ) :
    (∫ z, complexRealQuadratic c a b d e f z ∂L.law) =
      ∫ z, complexRealQuadratic c a b d e f z ∂(matchingComplexGaussianLaw L).law :=
  complex_real_quadratic_moment_matching L (matchingComplexGaussianLaw L)
    (matching_complex_gaussian_second_moment L).symm c a b d e f

end PeriodicBands
