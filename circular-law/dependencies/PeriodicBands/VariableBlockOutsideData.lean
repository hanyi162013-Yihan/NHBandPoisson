module

public import PeriodicBands.VariableBlockSampling
public import PeriodicBands.MatrixInverseMeasurability

/-! # Exposed unequal-width blocks and a common norm cap -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def VariableBlockOutsideData (v : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | r + 1 => VariableBlockOutsideData v r ×
      (Matrix (VariableBlockIndex v r) (Fin (v r)) ℂ ×
        (Matrix (Fin (v r)) (VariableBlockIndex v r) ℂ × Matrix (Fin (v r)) (Fin (v r)) ℂ))

instance variableBlockOutsideDataMeasurableSpace (v : ℕ → ℕ) (r : ℕ) :
    MeasurableSpace (VariableBlockOutsideData v r) := by
  induction r with
  | zero => exact inferInstanceAs (MeasurableSpace Unit)
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (MeasurableSpace (VariableBlockOutsideData v r ×
        (Matrix (VariableBlockIndex v r) (Fin (v r)) ℂ ×
          (Matrix (Fin (v r)) (VariableBlockIndex v r) ℂ × Matrix (Fin (v r)) (Fin (v r)) ℂ))))

def variableOutsideNorm (v : ℕ → ℕ) : (r : ℕ) → VariableBlockOutsideData v r → ℝ
  | 0, _ => 0
  | r + 1, x => max (variableOutsideNorm v r x.1) (max ‖x.2.1‖ (max ‖x.2.2.1‖ ‖x.2.2.2‖))

theorem variableOutsideNorm_nonneg (v : ℕ → ℕ) (r : ℕ) (x : VariableBlockOutsideData v r) :
    0 ≤ variableOutsideNorm v r x := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (ih x.1).trans (le_max_left _ _)

theorem variableOutsideNorm_measurable (v : ℕ → ℕ) (r : ℕ) : Measurable (variableOutsideNorm v r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      exact (ih.comp measurable_fst).max
        ((measurable_fst.comp measurable_snd).norm.max
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).norm.max
            (measurable_snd.comp (measurable_snd.comp measurable_snd)).norm))

theorem variableOutsideNorm_components (v : ℕ → ℕ) (r : ℕ) (x : VariableBlockOutsideData v (r + 1)) :
    variableOutsideNorm v r x.1 ≤ variableOutsideNorm v (r + 1) x ∧
      ‖x.2.1‖ ≤ variableOutsideNorm v (r + 1) x ∧
      ‖x.2.2.1‖ ≤ variableOutsideNorm v (r + 1) x ∧
      ‖x.2.2.2‖ ≤ variableOutsideNorm v (r + 1) x := by
  dsimp only [variableOutsideNorm]
  refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_, ?_⟩
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

end PeriodicBands
