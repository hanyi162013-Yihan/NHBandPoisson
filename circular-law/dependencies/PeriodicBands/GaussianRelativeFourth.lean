module

public import PeriodicBands.SingleShiftSecondMoment
public import PeriodicBands.GaussianExceptionalPhaseFourth
public import EllipticLaw.Appendix.FiniteMeasureCauchySchwarz

/-! # The actual Gaussian fourth-to-second moment ratio is bounded by the weighted cycle expectation for one arbitrary shift per row -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw EllipticLaw.Section4
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem gaussian_affine_relative_fourth_cycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : PermutationPhases ι) (d : ι → ι) (b c : Matrix ι ι ℂ)
    (hOff : ∀ i j, j ≠ d i → b i j = 0)
    (hPositive : 0 < Matrix.permanent (singleShiftVariance b c)) :
    let μ := Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => standardGaussianRealEntryLaw.complexLaw))
    let P := independentPhaseValue w (singleShiftAffineFamily b c)
    let k := fun i j => gaussianShiftFourthRatio (‖c i j‖ ^ 2) (‖b i j‖ ^ 2)
    let hV := fun i j => add_nonneg (sq_nonneg ‖b i j‖) (sq_nonneg ‖c i j‖)
    Integrable (fun x => ‖P x‖ ^ 2) μ ∧ Integrable (fun x => ‖P x‖ ^ 4) μ ∧
      (∫ x, ‖P x‖ ^ 2 ∂μ) = Matrix.permanent (singleShiftVariance b c) ∧
      1 ≤ (∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 ∧
      (∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 ≤
        pairCycleExpectation (singleShiftVariance b c) hV hPositive k ∧
      Real.log ((∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2) ≤
        Real.log (pairCycleExpectation (singleShiftVariance b c) hV hPositive k) := by
  let μ := Measure.pi (fun _ : ι => Measure.pi (fun _ : ι => standardGaussianRealEntryLaw.complexLaw))
  let P := independentPhaseValue w (singleShiftAffineFamily b c)
  let k := fun i j => gaussianShiftFourthRatio (‖c i j‖ ^ 2) (‖b i j‖ ^ 2)
  let hV := fun i j => add_nonneg (sq_nonneg ‖b i j‖) (sq_nonneg ‖c i j‖)
  change Integrable (fun x => ‖P x‖ ^ 2) μ ∧ Integrable (fun x => ‖P x‖ ^ 4) μ ∧
    (∫ x, ‖P x‖ ^ 2 ∂μ) = Matrix.permanent (singleShiftVariance b c) ∧
    1 ≤ (∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 ∧
    (∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 ≤
      pairCycleExpectation (singleShiftVariance b c) hV hPositive k ∧ _
  let L := standardGaussianRealEntryLaw.toCenteredUnitLaw
  have hLaw : L.law = standardGaussianRealEntryLaw.complexLaw := rfl
  have hSecond : Integrable (fun x => ‖P x‖ ^ 2) μ ∧
      (∫ x, ‖P x‖ ^ 2 ∂μ) = Matrix.permanent (singleShiftVariance b c) := by
    simpa only [EllipticLaw.Section4.sampleMeasure, rowMeasure, hLaw] using single_shift_phase_second_moment L w d b c hOff
  have hFourth : Integrable (fun x => ‖P x‖ ^ 4) μ ∧
      (∫ x, ‖P x‖ ^ 4 ∂μ) ≤ Matrix.permanent (singleShiftVariance b c) ^ 2 *
        pairCycleExpectation (singleShiftVariance b c) hV hPositive k :=
    gaussian_exceptional_phase_fourth_bound w d b c hOff hPositive
  have hiSquare : Integrable (fun x => (‖P x‖ ^ 2) ^ 2) μ := by
    simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 from rfl] using hFourth.1
  have hSquare : (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 ≤ ∫ x, ‖P x‖ ^ 4 ∂μ := by
    have hh := integral_square_le_mass_mul_square_integral μ hSecond.1 hiSquare
    simpa only [probReal_univ, one_mul, ← pow_mul, show (2 : ℕ) * 2 = 4 from rfl] using hh
  have hDen : 0 < (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 := by
    rw [hSecond.2]
    exact sq_pos_of_pos hPositive
  have hLower : 1 ≤ (∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 :=
    (le_div_iff₀ hDen).2 (by simpa only [one_mul] using hSquare)
  have hUpper : (∫ x, ‖P x‖ ^ 4 ∂μ) / (∫ x, ‖P x‖ ^ 2 ∂μ) ^ 2 ≤
      pairCycleExpectation (singleShiftVariance b c) hV hPositive k :=
    (div_le_iff₀ hDen).2 (by rw [hSecond.2]; simpa only [mul_comm] using hFourth.2)
  exact ⟨hSecond.1, hFourth.1, hSecond.2, hLower, hUpper,
    Real.log_le_log (lt_of_lt_of_le zero_lt_one hLower) hUpper⟩

end PeriodicBands
