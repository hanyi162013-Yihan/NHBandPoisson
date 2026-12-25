module

public import PeriodicBands.ComplexEntryPhaseRotation
public import PeriodicBands.ComplexMatrixEntryReplacement

/-! # C.33 for arbitrary complex matrix coefficients, with exactly the same variance-weighted remainder -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def complexCoefficientPhase (z : ℂ) : ℂ := if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem complex_coefficient_phase_norm (z : ℂ) : ‖complexCoefficientPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [complexCoefficientPhase, hz]
  · simp only [complexCoefficientPhase, hz, ite_false, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
    exact div_self (norm_ne_zero_iff.mpr hz)

theorem complex_coefficient_phase_factor (z : ℂ) : (‖z‖ : ℂ) * complexCoefficientPhase z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [complexCoefficientPhase, if_neg hz]
    have hc : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    field_simp

def complexPhaseLabels {ι : Type*} (u : ι → ℂ) (x : ι → ℂ) : ι → ℂ := fun p => u p * x p

theorem complex_phase_labels_measurePreserving {ι : Type*} [Fintype ι]
    (laws : ι → CenteredUnitLaw) (u : ι → ℂ) (hu : ∀ p, ‖u p‖ = 1) :
    MeasurePreserving (complexPhaseLabels u) (Measure.pi (fun p => (laws p).law))
      (Measure.pi (fun p => (rotateComplexEntryLaw (laws p) (u p) (hu p)).law)) :=
  measurePreserving_pi _ _ (fun p => rotate_complex_entry_measurePreserving (laws p) (u p) (hu p))

def complexCoefficientProfileMatrix {ι : Type*} (K D : Matrix ι ι ℂ) (x : ι × ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => K i j * x (i, j) + D i j

theorem complexCoefficientProfileMatrix_continuous {ι : Type*} [Fintype ι]
    (K D : Matrix ι ι ℂ) : Continuous (complexCoefficientProfileMatrix K D) := by
  unfold complexCoefficientProfileMatrix
  fun_prop

theorem complex_coefficient_matrix_phase_readout {ι : Type*} (K D : Matrix ι ι ℂ) (x : ι × ι → ℂ) :
    complexVarianceProfileMatrix (fun i j => ‖K i j‖ ^ 2) D
      (complexPhaseLabels (fun p => complexCoefficientPhase (K p.1 p.2)) x) = complexCoefficientProfileMatrix K D x := by
  funext i j
  simp only [complexVarianceProfileMatrix, complexPhaseLabels, complexCoefficientProfileMatrix,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), ← mul_assoc, complex_coefficient_phase_factor]

theorem expected_complex_coefficient_entry_replacement
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (L R : ι × ι → CenteredUnitLaw)
    (hSecond : ∀ p, complexEntrySecondMoment (L p) = complexEntrySecondMoment (R p))
    (K D : Matrix ι ι ℂ) {η : ℝ} (hη : 0 < η) :
    |(∫ x, regularizedLogDet (complexCoefficientProfileMatrix K D x) η ∂complexFlatEntryMeasure R) -
      (∫ x, regularizedLogDet (complexCoefficientProfileMatrix K D x) η ∂complexFlatEntryMeasure L)| ≤
      ∑ i, ∑ j, (2 * ‖K i j‖ ^ 2 / (Fintype.card ι * η ^ 2)) *
        (complexLindebergMoment (L (i, j)) (‖K i j‖ / η) +
          complexLindebergMoment (R (i, j)) (‖K i j‖ / η)) := by
  let S := fun i j => ‖K i j‖ ^ 2
  let u := fun p : ι × ι => complexCoefficientPhase (K p.1 p.2)
  have hu : ∀ p, ‖u p‖ = 1 := fun p => complex_coefficient_phase_norm _
  let L' := fun p => rotateComplexEntryLaw (L p) (u p) (hu p)
  let R' := fun p => rotateComplexEntryLaw (R p) (u p) (hu p)
  have hSecond' : ∀ p, complexEntrySecondMoment (L' p) = complexEntrySecondMoment (R' p) := by
    intro p
    simp only [L', R', rotate_complex_entry_second_moment, hSecond p]
  have hMain := expected_complex_regularized_entry_replacement L' R' hSecond' S (fun _ _ => sq_nonneg _) D hη
  have hObs : Measurable (fun x => regularizedLogDet (complexVarianceProfileMatrix S D x) η) :=
    (contDiff_regularizedLogDet (ι := ι) 0 hη).continuous.measurable.comp (complexVarianceProfileMatrix_measurable S D)
  have hLeft := integral_comp_measurePreserving (complex_phase_labels_measurePreserving L u hu) hObs.aestronglyMeasurable
  have hRight := integral_comp_measurePreserving (complex_phase_labels_measurePreserving R u hu) hObs.aestronglyMeasurable
  simp only [S, u, complex_coefficient_matrix_phase_readout] at hLeft hRight
  change (∫ x, regularizedLogDet (complexCoefficientProfileMatrix K D x) η ∂complexFlatEntryMeasure L) =
    ∫ x, regularizedLogDet (complexVarianceProfileMatrix S D x) η ∂complexFlatEntryMeasure L' at hLeft
  change (∫ x, regularizedLogDet (complexCoefficientProfileMatrix K D x) η ∂complexFlatEntryMeasure R) =
    ∫ x, regularizedLogDet (complexVarianceProfileMatrix S D x) η ∂complexFlatEntryMeasure R' at hRight
  rw [← hLeft, ← hRight] at hMain
  simpa only [L', R', S, rotate_complex_entry_lindeberg_moment, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg _)] using hMain

end PeriodicBands
