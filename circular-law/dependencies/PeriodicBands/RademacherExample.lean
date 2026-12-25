module

public import PeriodicBands.RealEntryLaw

/-! # A scalar-band entry law with nonzero atoms and zero near-zero loss

The Rademacher law satisfies every scalar entry-law hypothesis in Theorem 1.1,
and its actual complex sampling law fails the earlier Dini condition. Spectral
convergence still requires the separate scalar-band theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def rademacherLaw : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

instance rademacherLaw_probability : IsProbabilityMeasure rademacherLaw where
  measure_univ := by
    norm_num [rademacherLaw, Measure.add_apply, Measure.smul_apply]
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_add]

theorem rademacherLaw_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : Integrable f rademacherLaw :=
  ((integrable_dirac (by finiteness)).smul_measure (by norm_num)).add_measure
    ((integrable_dirac (by finiteness)).smul_measure (by norm_num))

theorem rademacherLaw_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    (∫ x, f x ∂rademacherLaw) = (1 / 2 : ℝ) • f 1 + (1 / 2 : ℝ) • f (-1) := by
  rw [rademacherLaw, integral_add_measure
    ((integrable_dirac (by finiteness)).smul_measure (by norm_num))
    ((integrable_dirac (by finiteness)).smul_measure (by norm_num))]
  simp [integral_smul_measure]

def rademacherEntryLaw : RealEntryLaw where
  law := rademacherLaw
  probability := inferInstance
  memLp := (memLp_two_iff_integrable_sq_norm (rademacherLaw_integrable (fun x => x)).aestronglyMeasurable).mpr
    (rademacherLaw_integrable _)
  centered := by rw [rademacherLaw_integral]; norm_num
  variance := by rw [rademacherLaw_integral]; norm_num

theorem rademacherLaw_nearZero_moment_zero {α : ℝ} (hα : 0 < α) :
    (∫⁻ x, nearZeroLoss x ^ α ∂rademacherLaw) = 0 := by
  simp [rademacherLaw, lintegral_add_measure, lintegral_smul_measure,
    nearZeroLoss, ENNReal.zero_rpow_of_pos hα]

theorem rademacherLaw_finite_nearZero_first_moment : HasFiniteNearZeroMoment rademacherLaw 1 := by
  unfold HasFiniteNearZeroMoment
  rw [rademacherLaw_nearZero_moment_zero zero_lt_one]
  exact bot_lt_top

theorem rademacherLaw_some_nearZero_moment : HasSomeNearZeroMoment rademacherLaw :=
  ⟨1, zero_lt_one, rademacherLaw_finite_nearZero_first_moment⟩

theorem rademacherLaw_atom_one : rademacherLaw {1} = 1 / 2 := by
  norm_num [rademacherLaw, Measure.add_apply, Measure.smul_apply, Pi.single_apply]

theorem rademacher_complex_not_dini :
    ¬ EllipticLaw.Section4.HasDiniSmallBall rademacherEntryLaw.complexLaw := by
  intro hD
  letI := EllipticLaw.Section4.dini_noAtoms rademacherEntryLaw.complexLaw hD
  have h1 := measure_singleton (μ := rademacherEntryLaw.complexLaw) ((1 : ℝ) : ℂ)
  rw [RealEntryLaw.complexLaw_atom] at h1
  change rademacherLaw {1} = 0 at h1
  rw [rademacherLaw_atom_one] at h1
  norm_num at h1

end PeriodicBands
