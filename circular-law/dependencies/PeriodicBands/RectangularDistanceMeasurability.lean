module

public import PeriodicBands.OriginalRectangularInverseGram
public import PeriodicBands.OriginalCoordinateSelection

/-! # Borel omitted-row failures and exact deterministic row selection -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem rectangular_row_failure_measurableSet {w k : ℕ} (a : ℝ)
    (θ : Fin (k + 1) → Fin w → ℝ) (D : Matrix (Fin (k + 1)) (Fin w) ℂ) :
    MeasurableSet {x : Fin (k + 1) → Fin w → ℝ | ∃ i : Fin (k + 1),
      ‖greedyProjectionResidual (fullOmittedRowProjection
        (fun j => physicalOriginalRow (w : ℝ) (θ j) (D j)) i x)
        (physicalOriginalRow (w : ℝ) (θ i) (D i) (x i))‖ <
          a * Real.sqrt (((w - k : ℕ) : ℝ) / w)} := by
  classical
  let row := fun j => physicalOriginalRow (w : ℝ) (θ j) (D j)
  have hRow : ∀ j, Measurable (row j) := fun j => (physicalOriginalRow_continuous _ _ _).measurable
  have hDistance (i : Fin (k + 1)) : Measurable (fun x : Fin (k + 1) → Fin w → ℝ =>
      ‖greedyProjectionResidual (fullOmittedRowProjection row i x) (row i (x i))‖) := by
    have hPair : Measurable (fun x : Fin (k + 1) → Fin w → ℝ =>
        (fullOmittedRowProjection row i x, row i (x i))) :=
      (fullOmittedRowProjection_measurable row hRow i).prodMk ((hRow i).comp (measurable_pi_apply i))
    exact ((greedyProjectionResidual_continuous w).measurable.comp hPair).norm
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion (fun i => measurableSet_lt (hDistance i) measurable_const)

theorem original_selected_rows_measurePreserving {F : Type*} (laws : F → RealEntryLaw)
    {r w : ℕ} (tags : Fin w → Fin w → F) (e : Fin r ↪ Fin w) :
    MeasurePreserving (fun x : Fin w → Fin w → ℝ => fun i => x (e i))
      (Measure.pi (fun i : Fin w => Measure.pi (fun j => (laws (tags i j)).law)))
      (Measure.pi (fun i : Fin r => Measure.pi (fun j => (laws (tags (e i) j)).law))) :=
  independent_coordinate_restriction_measurePreserving _ e e.injective

end PeriodicBands
