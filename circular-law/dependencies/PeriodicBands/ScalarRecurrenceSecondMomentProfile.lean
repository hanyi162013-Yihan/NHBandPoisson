module

public import PeriodicBands.ScalarRecurrenceVariance
public import PeriodicBands.MatchingGaussianCoefficients
public import PeriodicBands.ScalarWordMinorGaussianMoments
public import PeriodicBands.OriginalWordCoefficientMoments

/-! # The literal recurrence activity profile gives every original-law minor second moment -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory ProbabilityTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def scalarRecurrenceSecondMomentProfile {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) : Matrix (Fin n) (Fin (n + 2 * w)) ℝ :=
  fun i p => scalarRecurrenceNoiseVariance θ i p + if scalarGaussianCenterColumn i = p then ‖z‖ ^ 2 else 0

theorem scalar_recurrence_second_moment_nonnegative {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) (i : Fin n) (p : Fin (n + 2 * w)) :
    0 ≤ scalarRecurrenceSecondMomentProfile θ z i p := by
  unfold scalarRecurrenceSecondMomentProfile
  exact add_nonneg (scalar_recurrence_noise_variance_nonneg θ i p) (by split_ifs <;> positivity)

theorem scalar_recurrence_second_moment_subprofile {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) (cols : Fin n → Fin (n + 2 * w)) :
    singleShiftVariance (matchingGaussianShift scalarGaussianCenterColumn cols z)
        ((scalarRecurrenceNoiseCoefficient θ).submatrix id cols) =
      (scalarRecurrenceSecondMomentProfile θ z).submatrix id cols := by
  ext i j
  change ‖matchingGaussianShift scalarGaussianCenterColumn cols z i j‖ ^ 2 +
      ‖scalarRecurrenceNoiseCoefficient θ i (cols j)‖ ^ 2 =
    scalarRecurrenceNoiseVariance θ i (cols j) + if scalarGaussianCenterColumn i = cols j then ‖z‖ ^ 2 else 0
  rw [matching_gaussian_shift_norm]
  by_cases h : scalarGaussianCenterColumn i = cols j <;>
    simp [matchingVarianceMask, h, scalarRecurrenceNoiseVariance, add_comm]

theorem scalar_word_minor_gaussian_second_moment_permanent {w n m r : ℕ} (hw : 0 < w)
    (hLength : 2 * w ≤ n) (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) :
    (∫ x, ‖scalarWordMinorPolynomial (originalRectangularNoise θ x) z e I J‖ ^ 2
      ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin (2 * w + 1) => gaussianReal 0 1))) =
      Matrix.permanent ((scalarRecurrenceSecondMomentProfile θ z).submatrix id
        (Set.powersetCard.ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J))) := by
  classical
  have hn : 0 < n := by omega
  letI : Nonempty (Fin n) := Fintype.card_pos_iff.mp (by simpa only [Fintype.card_fin] using hn)
  let cols := Set.powersetCard.ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J)
  let shift := matchingGaussianShift scalarGaussianCenterColumn cols z
  let noise := (scalarRecurrenceNoiseCoefficient θ).submatrix id cols
  obtain ⟨exception, hOff⟩ := matching_gaussian_shift_exception scalarGaussianCenterColumn cols cols.injective z
  let L := standardGaussianRealEntryLaw.toCenteredUnitLaw
  have hLaw : L.law = standardGaussianRealEntryLaw.complexLaw := rfl
  have hSecond : (∫ x, ‖independentPhaseValue (determinantPhases (Fin n)) (singleShiftAffineFamily shift noise) x‖ ^ 2
      ∂Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => standardGaussianRealEntryLaw.complexLaw))) =
      Matrix.permanent (singleShiftVariance shift noise) := by
    simpa only [EllipticLaw.Section4.sampleMeasure, EllipticLaw.Section4.rowMeasure, hLaw] using
      (single_shift_phase_second_moment L (determinantPhases (Fin n)) exception shift noise hOff).2
  have hMoment := scalar_word_minor_gaussian_moment_integral hLength hSize θ z e I J 2
  exact hMoment.trans (hSecond.trans (congrArg Matrix.permanent (scalar_recurrence_second_moment_subprofile θ z cols)))

theorem original_word_minor_second_moment_permanent {w n m r : ℕ} (hw : 0 < w)
    (hLength : 2 * w ≤ n) (hSize : m + r = 2 * w)
    (laws : Fin n → Fin (2 * w + 1) → RealEntryLaw)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) :
    Integrable (fun x => ‖scalarWordMinorPolynomial (originalRectangularNoise θ x) z e I J‖ ^ 2)
        (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) ∧
      (∫ x, ‖scalarWordMinorPolynomial (originalRectangularNoise θ x) z e I J‖ ^ 2
        ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      Matrix.permanent ((scalarRecurrenceSecondMomentProfile θ z).submatrix id
        (Set.powersetCard.ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J))) := by
  have hOriginal := original_word_coefficient_second_moment laws θ z e I J
  have hGaussian := original_word_coefficient_second_moment (fun _ _ => standardGaussianRealEntryLaw) θ z e I J
  exact ⟨hOriginal.1, hOriginal.2.trans (hGaussian.2.symm.trans
    (scalar_word_minor_gaussian_second_moment_permanent hw hLength hSize θ z e I J))⟩

end PeriodicBands
