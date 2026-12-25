module

public import PeriodicBands.SingleShiftSecondMoment
public import PeriodicBands.OriginalProfileAnnealedPotential

/-! # The actual original profile second moment and annealed potential are the permanent calibration -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory EllipticLaw EllipticLaw.Section4
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

theorem real_entry_complex_array_measurePreserving (law : RealEntryLaw) (M : ℕ) :
    MeasurePreserving (fun x : Fin M → Fin M → ℝ => fun i j => (x i j : ℂ))
      (Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin M => law.law)))
      (sampleMeasure law.toCenteredUnitLaw (Fin M)) := by
  have hOne : MeasurePreserving Complex.ofReal law.law law.complexLaw := ⟨by fun_prop, rfl⟩
  have hRow := measurePreserving_pi (fun _ : Fin M => law.law) (fun _ : Fin M => law.complexLaw) (fun _ => hOne)
  exact measurePreserving_pi (fun _ : Fin M => Measure.pi (fun _ : Fin M => law.law))
    (fun _ : Fin M => Measure.pi (fun _ : Fin M => law.complexLaw)) (fun _ => hRow)

theorem original_profile_second_moment_permanent {M : ℕ} (law : RealEntryLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) :
    (∫ x : Fin M → Fin M → ℝ, ‖(varianceProfileMatrix S 0 (Function.uncurry x) - z • 1).det‖ ^ 2
      ∂Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin M => law.law))) =
      (S + ‖z‖ ^ 2 • 1).permanent := by
  let b : Matrix (Fin M) (Fin M) ℂ := -z • 1
  let c : Matrix (Fin M) (Fin M) ℂ := fun i j => (Real.sqrt (S i j) : ℂ)
  have hOff (i j : Fin M) (hji : j ≠ i) : b i j = 0 := by
    simp only [b, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, if_neg (Ne.symm hji), mul_zero]
  have hSecond := single_shift_phase_second_moment law.toCenteredUnitLaw (determinantPhases (Fin M)) id b c hOff
  have hPhase (x : Fin M → Fin M → ℂ) :
      independentPhaseValue (determinantPhases (Fin M)) (singleShiftAffineFamily b c) x =
        Matrix.det (fun i j => b i j + c i j * x i j) := determinantPhases_sum _
  have hValue (x : Fin M → Fin M → ℝ) :
      independentPhaseValue (determinantPhases (Fin M)) (singleShiftAffineFamily b c) (fun i j => (x i j : ℂ)) =
        (varianceProfileMatrix S 0 (Function.uncurry x) - z • 1).det := by
    rw [hPhase]
    congr 1
    ext i j
    simp only [b, c, varianceProfileMatrix, Function.uncurry_apply_pair, Matrix.zero_apply, add_zero,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  have hVariance : singleShiftVariance b c = S + ‖z‖ ^ 2 • 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [singleShiftVariance, b, c, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true,
        mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hS i i), Matrix.add_apply]
      ring
    · simp only [singleShiftVariance, b, c, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, if_neg hij,
        mul_zero, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_add,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hS i j), Matrix.add_apply, add_zero]
  have hMP := real_entry_complex_array_measurePreserving law M
  have hMean := integral_comp_measurePreserving hMP hSecond.1.aestronglyMeasurable
  change (∫ x : Fin M → Fin M → ℝ,
    ‖independentPhaseValue (determinantPhases (Fin M)) (singleShiftAffineFamily b c) (fun i j => (x i j : ℂ))‖ ^ 2
    ∂Measure.pi (fun _ : Fin M => Measure.pi (fun _ : Fin M => law.law))) = _ at hMean
  simp_rw [hValue] at hMean
  exact hMean.trans (hSecond.2.trans (congrArg Matrix.permanent hVariance))

theorem original_profile_annealed_eq_permanent_pressure {M : ℕ} (law : RealEntryLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j) (z : ℂ) :
    originalProfileAnnealedLogDet (fun _ _ => law) S z / M = permanentPressure S (fun _ => 0) z := by
  have hActivity : activityMatrix S (diagonalActivity (fun _ => 0) z) = S + ‖z‖ ^ 2 • 1 := by
    ext i j
    simp only [activityMatrix, diagonalActivity, sub_zero, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs <;> simp
  rw [originalProfileAnnealedLogDet, original_profile_second_moment_permanent law S hS,
    permanentPressure, hActivity, Fintype.card_fin]
  ring

end PeriodicBands
