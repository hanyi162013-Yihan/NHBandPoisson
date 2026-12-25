module

public import NHBandPoisson.CircularGaussian
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Integrability and moments of a circular complex Gaussian. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate

namespace NHBandPoisson

theorem circularGaussian_map_re (σ : ℝ≥0) :
    (circularGaussian σ).map Complex.re = gaussianReal 0 σ := by
  rw [circularGaussian, Measure.map_map Complex.continuous_re.measurable
    Complex.equivRealProdCLM.symm.continuous.measurable]
  change ((gaussianReal 0 σ).prod (gaussianReal 0 σ)).map Prod.fst = _
  exact measurePreserving_fst.map_eq

theorem circularGaussian_map_im (σ : ℝ≥0) :
    (circularGaussian σ).map Complex.im = gaussianReal 0 σ := by
  rw [circularGaussian, Measure.map_map Complex.continuous_im.measurable
    Complex.equivRealProdCLM.symm.continuous.measurable]
  change ((gaussianReal 0 σ).prod (gaussianReal 0 σ)).map Prod.snd = _
  exact measurePreserving_snd.map_eq

private theorem memLp_two_re_circularGaussian (σ : ℝ≥0) :
    MemLp Complex.re 2 (circularGaussian σ) := by
  have h : MemLp id 2 ((circularGaussian σ).map Complex.re) := by
    rw [circularGaussian_map_re]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    Complex.continuous_re.measurable.aemeasurable).1 h

private theorem memLp_two_im_circularGaussian (σ : ℝ≥0) :
    MemLp Complex.im 2 (circularGaussian σ) := by
  have h : MemLp id 2 ((circularGaussian σ).map Complex.im) := by
    rw [circularGaussian_map_im]
    exact memLp_id_gaussianReal 2
  exact (memLp_map_measure_iff measurable_id.aestronglyMeasurable
    Complex.continuous_im.measurable.aemeasurable).1 h

private theorem gaussian_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

theorem memLp_two_id_circularGaussian (σ : ℝ≥0) :
    MemLp (fun z : ℂ ↦ z) 2 (circularGaussian σ) := by
  apply (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).2
  simp_rw [gaussian_norm_sq_eq]
  exact ((memLp_two_iff_integrable_sq Complex.continuous_re.measurable.aestronglyMeasurable).1
    (memLp_two_re_circularGaussian σ)).add
    ((memLp_two_iff_integrable_sq Complex.continuous_im.measurable.aestronglyMeasurable).1
      (memLp_two_im_circularGaussian σ))

theorem integral_id_circularGaussian (σ : ℝ≥0) :
    (∫ z, z ∂circularGaussian σ) = 0 := by
  have hI : Integrable (fun z : ℂ ↦ z) (circularGaussian σ) :=
    (memLp_two_id_circularGaussian σ).integrable (by norm_num)
  apply Complex.ext
  · change RCLike.re (∫ z, z ∂circularGaussian σ) = 0
    rw [← integral_re hI]
    change (∫ z, Complex.re z ∂circularGaussian σ) = 0
    have he := integral_map (μ := circularGaussian σ) (f := fun x : ℝ ↦ x)
      Complex.continuous_re.measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [circularGaussian_map_re, integral_id_gaussianReal] at he
    exact he.symm
  · change RCLike.im (∫ z, z ∂circularGaussian σ) = 0
    rw [← integral_im hI]
    change (∫ z, Complex.im z ∂circularGaussian σ) = 0
    have he := integral_map (μ := circularGaussian σ) (f := fun x : ℝ ↦ x)
      Complex.continuous_im.measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [circularGaussian_map_im, integral_id_gaussianReal] at he
    exact he.symm

private theorem integral_sq_centered_gaussianReal (σ : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal 0 σ) = σ := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := σ)
  rw [variance_eq_integral (show AEMeasurable (fun x : ℝ ↦ x) (gaussianReal 0 σ) from
    measurable_id.aemeasurable), integral_id_gaussianReal] at h
  simpa only [sub_zero] using h

theorem integral_norm_sq_circularGaussian (σ : ℝ≥0) :
    (∫ z, ‖z‖ ^ 2 ∂circularGaussian σ) = 2 * (σ : ℝ) := by
  simp_rw [gaussian_norm_sq_eq]
  have hRe := (memLp_two_iff_integrable_sq Complex.continuous_re.measurable.aestronglyMeasurable).1
    (memLp_two_re_circularGaussian σ)
  have hIm := (memLp_two_iff_integrable_sq Complex.continuous_im.measurable.aestronglyMeasurable).1
    (memLp_two_im_circularGaussian σ)
  rw [integral_add hRe hIm]
  have hsq : Measurable (fun x : ℝ ↦ x ^ 2) := continuous_id.pow 2 |>.measurable
  rw [← integral_map Complex.continuous_re.measurable.aemeasurable hsq.aestronglyMeasurable,
    circularGaussian_map_re,
    ← integral_map Complex.continuous_im.measurable.aemeasurable hsq.aestronglyMeasurable,
    circularGaussian_map_im, integral_sq_centered_gaussianReal]
  ring

theorem integral_mul_conj_circularGaussian (σ : ℝ≥0) :
    (∫ z, z * conj z ∂circularGaussian σ) = (2 * (σ : ℝ) : ℝ) := by
  have he (z : ℂ) : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow, Complex.mul_conj']
  simp_rw [he, integral_complex_ofReal, integral_norm_sq_circularGaussian]

end NHBandPoisson
