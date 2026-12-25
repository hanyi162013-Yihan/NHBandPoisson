module

public import PeriodicBands.ComplexRegularizedQuadraticMatching
public import PeriodicBands.ComplexLindebergVarianceBudget

/-! # Complex single-entry expectation comparison from the actual C.32 bound and full covariance matching

The remainder is controlled under finite second moments. The comparison matches both
E|ξ|² and Eξ², with no independence assumption on real and imaginary parts. -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def complexRegularizedEntryValue (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (v : ℂ) : ℝ :=
  regularizedLogDet (A + Matrix.single i j v) η

def complexRegularizedEntryRemainder (A : Matrix ι ι ℂ) (η : ℝ) (i j : ι) (x : ℂ) : ℝ :=
  complexRegularizedEntryValue A η i j x - complexRegularizedEntryQuadratic A η i j x

theorem complexRegularizedEntryValue_scaled_continuous (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η)
    (i j : ι) (s : ℝ) :
    Continuous (fun y : ℂ => complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y)) := by
  have hSingle : Continuous (Matrix.single i j : ℂ → Matrix ι ι ℂ) :=
    (Matrix.singleLinearMap ℂ i j : ℂ →ₗ[ℂ] Matrix ι ι ℂ).continuous_of_finiteDimensional
  exact (contDiff_regularizedLogDet (ι := ι) 3 hη).continuous.comp
    (continuous_const.add (hSingle.comp (continuous_const.mul continuous_id)))

theorem complex_regularizedEntryRemainder_scaled_measurable (A : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η)
    (i j : ι) (s : ℝ) : Measurable (fun y => complexRegularizedEntryRemainder A η i j ((Real.sqrt s : ℂ) * y)) := by
  have hSingle : Continuous (Matrix.single i j : ℂ → Matrix ι ι ℂ) :=
    (Matrix.singleLinearMap ℂ i j : ℂ →ₗ[ℂ] Matrix ι ι ℂ).continuous_of_finiteDimensional
  have hF : Continuous (fun y : ℂ => complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y)) :=
    (contDiff_regularizedLogDet (ι := ι) 3 hη).continuous.comp
      (continuous_const.add (hSingle.comp (continuous_const.mul continuous_id)))
  have hP : Continuous (fun y : ℂ => complexRegularizedEntryQuadratic A η i j ((Real.sqrt s : ℂ) * y)) :=
    (complex_regularized_entry_quadratic_continuous A hη i j).comp (continuous_const.mul continuous_id)
  exact (hF.sub hP).measurable

theorem complex_entry_remainder_integrable (L : CenteredUnitLaw) (A : Matrix ι ι ℂ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    Integrable (fun y => complexRegularizedEntryRemainder A η i j ((Real.sqrt s : ℂ) * y)) L.law := by
  have hInt := (complex_C32_scalar_remainder_integrable (N := (Fintype.card ι : ℝ)) L hs hη).const_mul 2
  apply hInt.mono' (complex_regularizedEntryRemainder_scaled_measurable A hη i j s).aestronglyMeasurable
  apply ae_of_all
  intro y
  rw [Real.norm_eq_abs]
  exact (complex_regularized_entry_C32_scaled A hη hs i j y).trans_eq (by ring)

theorem complex_entry_line_integrable (L : CenteredUnitLaw) (A : Matrix ι ι ℂ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    Integrable (fun y => complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y)) L.law := by
  have h := (complex_entry_remainder_integrable L A hη hs i j).add
    (complex_regularized_entry_quadratic_scaled_integrable L A hη i j (Real.sqrt s))
  convert h using 1
  funext y
  change complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y) =
    complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y) -
      complexRegularizedEntryQuadratic A η i j ((Real.sqrt s : ℂ) * y) +
      complexRegularizedEntryQuadratic A η i j ((Real.sqrt s : ℂ) * y)
  ring

theorem complex_entry_remainder_expectation_bound (L : CenteredUnitLaw) (A : Matrix ι ι ℂ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    |∫ y, complexRegularizedEntryRemainder A η i j ((Real.sqrt s : ℂ) * y) ∂L.law| ≤
      (2 * s / (Fintype.card ι * η ^ 2)) * complexLindebergMoment L (Real.sqrt s / η) := by
  have hRem := complex_entry_remainder_integrable L A hη hs i j
  have hInt := (complex_C32_scalar_remainder_integrable (N := (Fintype.card ι : ℝ)) L hs hη).const_mul 2
  have hPoint (y : ℂ) : |complexRegularizedEntryRemainder A η i j ((Real.sqrt s : ℂ) * y)| ≤
      2 * ((s * ‖y‖ ^ 2 / (Fintype.card ι * η ^ 2)) * min 1 (Real.sqrt s * ‖y‖ / η)) :=
    (complex_regularized_entry_C32_scaled A hη hs i j y).trans_eq (by ring)
  have hBound := integral_mono hRem.abs hInt hPoint
  rw [integral_const_mul, complex_C32_scalar_remainder_expectation L hs hη] at hBound
  have hAbs : |∫ y, complexRegularizedEntryRemainder A η i j ((Real.sqrt s : ℂ) * y) ∂L.law| ≤
      ∫ y, |complexRegularizedEntryRemainder A η i j ((Real.sqrt s : ℂ) * y)| ∂L.law := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun y => complexRegularizedEntryRemainder A η i j ((Real.sqrt s : ℂ) * y))
  exact (hAbs.trans hBound).trans_eq (by ring)

theorem complex_single_entry_regularized_mean_expansion (L : CenteredUnitLaw) (A : Matrix ι ι ℂ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    |(∫ y, complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y) ∂L.law) -
      (∫ y, complexRegularizedEntryQuadratic A η i j ((Real.sqrt s : ℂ) * y) ∂L.law)| ≤
        (2 * s / (Fintype.card ι * η ^ 2)) * complexLindebergMoment L (Real.sqrt s / η) := by
  rw [← integral_sub (complex_entry_line_integrable L A hη hs i j)
    (complex_regularized_entry_quadratic_scaled_integrable L A hη i j (Real.sqrt s))]
  exact complex_entry_remainder_expectation_bound L A hη hs i j

theorem complex_single_entry_regularized_comparison (L G : CenteredUnitLaw)
    (hSecond : complexEntrySecondMoment L = complexEntrySecondMoment G) (A : Matrix ι ι ℂ)
    {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    |(∫ y, complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y) ∂L.law) -
      (∫ y, complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y) ∂G.law)| ≤
        (2 * s / (Fintype.card ι * η ^ 2)) *
          (complexLindebergMoment L (Real.sqrt s / η) + complexLindebergMoment G (Real.sqrt s / η)) := by
  let a := ∫ y, complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y) ∂L.law
  let b := ∫ y, complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y) ∂G.law
  let m := ∫ y, complexRegularizedEntryQuadratic A η i j ((Real.sqrt s : ℂ) * y) ∂L.law
  have hL := complex_single_entry_regularized_mean_expansion L A hη hs i j
  have hG := complex_single_entry_regularized_mean_expansion G A hη hs i j
  rw [← complex_regularized_entry_quadratic_scaled_matching L G hSecond A hη i j (Real.sqrt s)] at hG
  have h : |a - b| ≤ |a - m| + |b - m| := by
    rw [show a - b = (a - m) - (b - m) by ring]
    exact abs_sub _ _
  exact (h.trans (add_le_add hL hG)).trans_eq (by ring)

theorem matching_complex_gaussian_single_entry_comparison (L : CenteredUnitLaw)
    (A : Matrix ι ι ℂ) {η s : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (i j : ι) :
    |(∫ y, complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y) ∂L.law) -
      (∫ y, complexRegularizedEntryValue A η i j ((Real.sqrt s : ℂ) * y)
        ∂(matchingComplexGaussianLaw L).law)| ≤
        (2 * s / (Fintype.card ι * η ^ 2)) *
          (complexLindebergMoment L (Real.sqrt s / η) +
            complexLindebergMoment (matchingComplexGaussianLaw L) (Real.sqrt s / η)) :=
  complex_single_entry_regularized_comparison L (matchingComplexGaussianLaw L)
    (matching_complex_gaussian_second_moment L).symm A hη hs i j

end PeriodicBands
