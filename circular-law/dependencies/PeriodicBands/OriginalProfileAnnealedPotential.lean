module

public import PeriodicBands.DenseSquareLogMean
public import PeriodicBands.OriginalProfileDeterminantPositivity
public import PeriodicBands.NormalizedLogDetReverseShift
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # The actual annealed profile potential is continuous and locally integrable -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

def originalProfileAnnealedLogDet {M : ℕ} (laws : Fin M → Fin M → RealEntryLaw)
    (S : Matrix (Fin M) (Fin M) ℝ) (z : ℂ) : ℝ :=
  (1 / 2) * Real.log (∫ x : Fin M → Fin M → ℝ,
    ‖(varianceProfileMatrix S 0 (Function.uncurry x) - z • 1).det‖ ^ 2
    ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))

theorem original_profile_determinant_second_moment_eq {M : ℕ}
    (laws : Fin M → Fin M → RealEntryLaw) (S : Matrix (Fin M) (Fin M) ℝ) (z : ℂ) :
    (∫ x : Fin M → Fin M → ℝ, ‖(varianceProfileMatrix S 0 (Function.uncurry x) - z • 1).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) =
      determinantRowChoiceEnergy (fun i j => (Real.sqrt (S i j) : ℂ)) (-z • 1) := by
  have hMatrix (x : Fin M → Fin M → ℝ) :
      varianceProfileMatrix S 0 (Function.uncurry x) - z • 1 =
        fun i j => (Real.sqrt (S i j) : ℂ) * (x i j : ℂ) + (-z • (1 : Matrix (Fin M) (Fin M) ℂ)) i j := by
    ext i j
    simp only [varianceProfileMatrix, Matrix.sub_apply, Matrix.zero_apply, add_zero,
      Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Function.uncurry_apply_pair]
    ring
  simp_rw [hMatrix]
  exact original_deformed_determinant_second_moment laws _ _

theorem original_profile_annealed_log_det_continuous {M : ℕ}
    (laws : Fin M → Fin M → RealEntryLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hDiag : ∀ i, 0 < S i i) : Continuous (originalProfileAnnealedLogDet laws S) := by
  have hEnergy : Continuous (fun D : Matrix (Fin M) (Fin M) ℂ =>
      determinantRowChoiceEnergy (fun i j => (Real.sqrt (S i j) : ℂ)) D) := by
    unfold determinantRowChoiceEnergy
    apply continuous_finset_sum
    intro a _
    exact (row_choice_determinant_continuous _ a).norm.pow 2
  have hShift : Continuous (fun z : ℂ => -z • (1 : Matrix (Fin M) (Fin M) ℂ)) := by fun_prop
  have hQ : Continuous (fun z : ℂ => ∫ x : Fin M → Fin M → ℝ,
      ‖(varianceProfileMatrix S 0 (Function.uncurry x) - z • 1).det‖ ^ 2
      ∂Measure.pi (fun i => Measure.pi (fun j => (laws i j).law))) := by
    simpa only [original_profile_determinant_second_moment_eq, Function.comp_def] using hEnergy.comp hShift
  exact continuous_const.mul (hQ.log (fun z => (original_profile_determinant_second_moment_positive laws S hDiag z).ne'))

theorem original_profile_annealed_log_det_integrableOn {M : ℕ}
    (laws : Fin M → Fin M → RealEntryLaw) (S : Matrix (Fin M) (Fin M) ℝ)
    (hDiag : ∀ i, 0 < S i i) (s : Set ℂ) {R : ℝ} (hBound : ∀ z ∈ s, ‖z‖ ≤ R) :
    IntegrableOn (originalProfileAnnealedLogDet laws S) s := by
  have hCont := original_profile_annealed_log_det_continuous laws S hDiag
  have hInt : IntegrableOn (originalProfileAnnealedLogDet laws S) (Metric.closedBall (0 : ℂ) R) :=
    ContinuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) R) hCont.continuousOn
  exact hInt.mono_set (fun z hz => by simpa only [Metric.mem_closedBall, dist_zero_right] using hBound z hz)

end PeriodicBands
