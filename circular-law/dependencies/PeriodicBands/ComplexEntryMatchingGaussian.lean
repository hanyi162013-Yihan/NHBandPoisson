module

public import PeriodicBands.ComplexGaussianReferenceMoments
public import Mathlib.Analysis.RCLike.Sqrt

/-! # Every centered unit-variance complex law has an exact Gaussian covariance match -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

def complexEntrySecondMoment (L : CenteredUnitLaw) : ℂ := ∫ z, z ^ 2 ∂L.law

theorem centered_complex_entry_square_integrable (L : CenteredUnitLaw) :
    Integrable (fun z : ℂ => z ^ 2) L.law :=
  (L.memLp.integrable_mul L.memLp).congr (ae_of_all _ (fun z => (pow_two z).symm))

theorem complex_entry_second_moment_norm_le_one (L : CenteredUnitLaw) : ‖complexEntrySecondMoment L‖ ≤ 1 := by
  have h := norm_integral_le_integral_norm (f := fun z : ℂ => z ^ 2) (μ := L.law)
  simpa only [complexEntrySecondMoment, norm_pow, L.variance] using h

theorem complex_principal_sqrt_square (z : ℂ) : (Complex.sqrt z) ^ 2 = z := by
  calc
    _ = z ^ ((2⁻¹ : ℂ) * (2 : ℕ)) := (Complex.cpow_mul_nat z (2⁻¹ : ℂ) 2).symm
    _ = z := by norm_num

theorem complex_gaussian_mixture_measurable (a b : ℂ) : Measurable (complexGaussianMixture a b) :=
  (complexGaussianMixture a b).toContinuousLinearMap.measurable

def centeredGaussianMixtureLaw (a b : ℂ) (hNorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : CenteredUnitLaw where
  law := Measure.map (complexGaussianMixture a b) complexGaussianRawMeasure
  probability := (Measure.isProbabilityMeasure_map_iff (complex_gaussian_mixture_measurable a b).aemeasurable).mpr inferInstance
  memLp := by
    apply (memLp_map_measure_iff aestronglyMeasurable_id (complex_gaussian_mixture_measurable a b).aemeasurable).mpr
    exact complex_gaussian_mixture_memLp a b
  centered := by
    change (∫ z, id z ∂Measure.map (complexGaussianMixture a b) complexGaussianRawMeasure) = 0
    rw [integral_map (complex_gaussian_mixture_measurable a b).aemeasurable aestronglyMeasurable_id]
    exact complex_gaussian_mixture_mean a b
  variance := by
    rw [integral_map (complex_gaussian_mixture_measurable a b).aemeasurable (by fun_prop)]
    exact (complex_gaussian_mixture_second_moment a b).trans hNorm

theorem centered_gaussian_mixture_isGaussian (a b : ℂ) (hNorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    IsGaussian (centeredGaussianMixtureLaw a b hNorm).law := complex_gaussian_mixture_map_isGaussian a b

theorem centered_gaussian_mixture_second_moment (a b : ℂ) (hNorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    complexEntrySecondMoment (centeredGaussianMixtureLaw a b hNorm) = a ^ 2 := by
  unfold complexEntrySecondMoment
  change (∫ z, z ^ 2 ∂Measure.map (complexGaussianMixture a b) complexGaussianRawMeasure) = _
  rw [integral_map (complex_gaussian_mixture_measurable a b).aemeasurable (by fun_prop)]
  exact complex_gaussian_mixture_square_moment a b

theorem matching_complex_gaussian_coefficient_budget {τ : ℂ} (hτ : ‖τ‖ ≤ 1) :
    ‖Complex.sqrt τ‖ ^ 2 + ‖(Real.sqrt (1 - ‖τ‖) : ℂ)‖ ^ 2 = 1 := by
  have hA : ‖Complex.sqrt τ‖ ^ 2 = ‖τ‖ := by rw [← norm_pow, complex_principal_sqrt_square]
  rw [hA, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hτ)]
  ring

def matchingComplexGaussianLaw (L : CenteredUnitLaw) : CenteredUnitLaw :=
  centeredGaussianMixtureLaw (Complex.sqrt (complexEntrySecondMoment L))
    (Real.sqrt (1 - ‖complexEntrySecondMoment L‖))
    (matching_complex_gaussian_coefficient_budget (complex_entry_second_moment_norm_le_one L))

theorem matching_complex_gaussian_isGaussian (L : CenteredUnitLaw) :
    IsGaussian (matchingComplexGaussianLaw L).law := centered_gaussian_mixture_isGaussian _ _ _

theorem matching_complex_gaussian_second_moment (L : CenteredUnitLaw) :
    complexEntrySecondMoment (matchingComplexGaussianLaw L) = complexEntrySecondMoment L := by
  exact (centered_gaussian_mixture_second_moment _ _ _).trans (complex_principal_sqrt_square _)

theorem centered_complex_entry_matching_gaussian (L : CenteredUnitLaw) :
    ∃ G : CenteredUnitLaw, IsGaussian G.law ∧ complexEntrySecondMoment G = complexEntrySecondMoment L :=
  ⟨matchingComplexGaussianLaw L, matching_complex_gaussian_isGaussian L, matching_complex_gaussian_second_moment L⟩

end PeriodicBands
