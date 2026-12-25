module

public import PeriodicBands.CoarseBlockSampling
public import PeriodicBands.MatrixInverseMeasurability

/-! # Concrete exposed off-block data and a common norm cap -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def CoarseBlockOutsideData (w : ℕ) : ℕ → Type
  | 0 => Unit
  | r + 1 => CoarseBlockOutsideData w r ×
      (Matrix (CoarseBlockIndex w r) (Fin w) ℂ ×
        (Matrix (Fin w) (CoarseBlockIndex w r) ℂ × Matrix (Fin w) (Fin w) ℂ))

instance coarseBlockOutsideDataMeasurableSpace (w r : ℕ) :
    MeasurableSpace (CoarseBlockOutsideData w r) := by
  induction r with
  | zero => exact inferInstanceAs (MeasurableSpace Unit)
  | succ r ih =>
      letI := ih
      exact inferInstanceAs (MeasurableSpace (CoarseBlockOutsideData w r ×
        (Matrix (CoarseBlockIndex w r) (Fin w) ℂ ×
          (Matrix (Fin w) (CoarseBlockIndex w r) ℂ × Matrix (Fin w) (Fin w) ℂ))))

def coarseOutsideNorm (w : ℕ) : (r : ℕ) → CoarseBlockOutsideData w r → ℝ
  | 0, _ => 0
  | r + 1, x => max (coarseOutsideNorm w r x.1) (max ‖x.2.1‖ (max ‖x.2.2.1‖ ‖x.2.2.2‖))

theorem coarseOutsideNorm_nonneg (w r : ℕ) (x : CoarseBlockOutsideData w r) :
    0 ≤ coarseOutsideNorm w r x := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact (ih x.1).trans (le_max_left _ _)

theorem coarseOutsideNorm_measurable (w r : ℕ) : Measurable (coarseOutsideNorm w r) := by
  induction r with
  | zero => exact measurable_const
  | succ r ih =>
      exact (ih.comp measurable_fst).max
        ((measurable_fst.comp measurable_snd).norm.max
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).norm.max
            (measurable_snd.comp (measurable_snd.comp measurable_snd)).norm))

theorem coarseOutsideNorm_components (w r : ℕ) (x : CoarseBlockOutsideData w (r + 1)) :
    coarseOutsideNorm w r x.1 ≤ coarseOutsideNorm w (r + 1) x ∧
      ‖x.2.1‖ ≤ coarseOutsideNorm w (r + 1) x ∧
      ‖x.2.2.1‖ ≤ coarseOutsideNorm w (r + 1) x ∧
      ‖x.2.2.2‖ ≤ coarseOutsideNorm w (r + 1) x := by
  dsimp only [coarseOutsideNorm]
  refine ⟨le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _), ?_, ?_⟩
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

end PeriodicBands
