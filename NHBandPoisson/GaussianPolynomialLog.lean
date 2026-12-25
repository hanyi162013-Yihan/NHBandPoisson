module

public import NHBandPoisson.GaussianPolynomialNegativeLog
public import NHBandPoisson.GaussianPolynomialPositiveLog

/-! Logarithms of nonzero Gaussian polynomial evaluations, and of
ratios of such polynomials, are integrable. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace NHBandPoisson

theorem ofReal_norm_log_eq_parts (z : ℂ) :
    ENNReal.ofReal ‖Real.log ‖z‖‖=positiveLogNorm z+negativeLogNorm z := by
  unfold positiveLogNorm negativeLogNorm
  by_cases h : 0≤Real.log ‖z‖
  · rw [Real.norm_of_nonneg h,ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr h),add_zero]
  · have h' := le_of_not_ge h
    rw [Real.norm_of_nonpos h',ENNReal.ofReal_eq_zero.mpr h',zero_add]

theorem integrable_log_norm_of_parts {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (hf : Measurable f)
    (hp : (∫⁻ x, positiveLogNorm (f x) ∂μ)<⊤)
    (hn : (∫⁻ x, negativeLogNorm (f x) ∂μ)<⊤) :
    Integrable (fun x ↦ Real.log ‖f x‖) μ := by
  refine ⟨(Real.measurable_log.comp hf.norm).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp_rw [ofReal_norm_log_eq_parts]
  have h : Measurable (fun x ↦ positiveLogNorm (f x)) := measurable_positiveLogNorm.comp hf
  rw [lintegral_add_left h]
  exact ENNReal.add_lt_top.mpr ⟨hp,hn⟩

theorem integrable_log_norm_mvPolynomial_entryLaw {I : Type*} [Fintype I] {W : ℕ} (hW : 0<W)
    (P : MvPolynomial I ℂ) (hP : P≠0) :
    Integrable (fun x ↦ Real.log ‖MvPolynomial.eval x P‖) (Measure.pi (fun _ : I ↦ entryLaw W)) := by
  apply integrable_log_norm_of_parts _ _ P.continuous_eval.measurable
  · exact lintegral_positiveLogNorm_mvPolynomial_lt_top (entryLaw W)
      (lintegral_positiveLogNorm_entryLaw_lt_top W) P
  · rw [entryLaw_eq_circularGaussian]
    exact lintegral_negativeLogNorm_mvPolynomial_gaussian_lt_top
      (by positivity : (0 : ℝ≥0)<(6*(W : ℝ≥0))⁻¹) P hP

theorem integrable_log_norm_mvPolynomial_ratio {I : Type*} [Fintype I] {W : ℕ} (hW : 0<W)
    (P Q : MvPolynomial I ℂ) (hP : P≠0) (hQ : Q≠0) :
    Integrable (fun x ↦ Real.log ‖MvPolynomial.eval x P / MvPolynomial.eval x Q‖)
      (Measure.pi (fun _ : I ↦ entryLaw W)) := by
  let := entryLaw_nullSingletonClass hW
  refine ((integrable_log_norm_mvPolynomial_entryLaw hW P hP).sub
    (integrable_log_norm_mvPolynomial_entryLaw hW Q hQ)).congr ?_
  filter_upwards [ae_eval_ne_zero_pi (entryLaw W) P hP,ae_eval_ne_zero_pi (entryLaw W) Q hQ] with x hx hq
  change Real.log ‖MvPolynomial.eval x P‖-Real.log ‖MvPolynomial.eval x Q‖ =
    Real.log ‖MvPolynomial.eval x P / MvPolynomial.eval x Q‖
  rw [norm_div,Real.log_div (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hq)]

end NHBandPoisson
