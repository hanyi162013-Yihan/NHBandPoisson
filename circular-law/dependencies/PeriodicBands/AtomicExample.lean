module

public import PeriodicBands.NearZeroLoss

/-! # The bounded three-point law in Corollary 1.4

This constructs and verifies the actual entry law. The two different spectral
conclusions require the separate scalar and full-block circular-law theorems.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def sparseRademacherLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (Real.sqrt 2) +
  (1 / 4 : ℝ≥0∞) • Measure.dirac (-Real.sqrt 2)

instance sparseRademacherLaw_probability : IsProbabilityMeasure sparseRademacherLaw where
  measure_univ := by
    norm_num [sparseRademacherLaw, Measure.add_apply, Measure.smul_apply]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add]

theorem sparseRademacherLaw_atom_zero : sparseRademacherLaw {0} = 1 / 2 := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  simp [sparseRademacherLaw, hs, Measure.add_apply, Measure.smul_apply]

theorem sparseRademacherLaw_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : Integrable f sparseRademacherLaw := by
  apply Integrable.add_measure
  · apply Integrable.add_measure
    · exact (integrable_dirac (by finiteness)).smul_measure (by norm_num)
    · exact (integrable_dirac (by finiteness)).smul_measure (by norm_num)
  · exact (integrable_dirac (by finiteness)).smul_measure (by norm_num)

theorem sparseRademacherLaw_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    (∫ x, f x ∂sparseRademacherLaw) =
      (1 / 2 : ℝ) • f 0 + (1 / 4 : ℝ) • f (Real.sqrt 2) + (1 / 4 : ℝ) • f (-Real.sqrt 2) := by
  have hi (a : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤) : Integrable f (c • Measure.dirac a) :=
    (integrable_dirac (by finiteness)).smul_measure hc
  rw [sparseRademacherLaw,
    integral_add_measure ((hi _ _ (by norm_num)).add_measure (hi _ _ (by norm_num))) (hi _ _ (by norm_num)),
    integral_add_measure (hi _ _ (by norm_num)) (hi _ _ (by norm_num))]
  simp [integral_smul_measure]

theorem sparseRademacherLaw_centered : (∫ x, x ∂sparseRademacherLaw) = 0 := by
  rw [sparseRademacherLaw_integral]
  simp

theorem sparseRademacherLaw_variance : (∫ x, x ^ 2 ∂sparseRademacherLaw) = 1 := by
  rw [sparseRademacherLaw_integral]
  norm_num [Real.sq_sqrt]

theorem sparseRademacherLaw_bounded : ∀ᵐ x ∂sparseRademacherLaw, |x| ≤ Real.sqrt 2 := by
  simp [ae_iff, sparseRademacherLaw, Measure.add_apply, Measure.smul_apply,
    abs_of_nonneg (Real.sqrt_nonneg 2)]

theorem sparseRademacherLaw_all_nearZero_moments_infinite {α : ℝ} (hα : 0 < α) :
    (∫⁻ x, nearZeroLoss x ^ α ∂sparseRademacherLaw) = ⊤ :=
  atom_zero_infinite_nearZero_moment sparseRademacherLaw
    (by rw [sparseRademacherLaw_atom_zero]; norm_num) hα

theorem sparseRademacherLaw_no_nearZero_moment : ¬ HasSomeNearZeroMoment sparseRademacherLaw :=
  atom_zero_no_nearZero_moment sparseRademacherLaw
    (by rw [sparseRademacherLaw_atom_zero]; norm_num)

end PeriodicBands
