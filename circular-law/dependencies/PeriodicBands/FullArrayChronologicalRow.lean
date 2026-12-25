module

public import PeriodicBands.ChronologicalOriginalRowBound
public import PeriodicBands.FiniteHistoryRestriction

/-! # Each chronological test on the same original full matrix sample -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem OriginalOrthogonalRowBound.full_array_chronological_row_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a) {w : ℕ} (hw : 0 < w)
    (tags : ℕ → Fin w → F) (θ : ℕ → Fin w → ℝ) (hθ : ∀ n j, θ n j ∈ Set.Icc ell L)
    (D : ℕ → Fin w → ℂ) {n N : ℕ} (hn : n + 1 ≤ N) :
    (Measure.pi (fun i : Fin N => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | ‖chronologicalRowResidual (fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)) n
        (finiteHistoryPrefix hn x)‖ < a * Real.sqrt (((w - n : ℕ) : ℝ) / w)} ≤
      3 * Real.exp (-a * (w - n : ℕ)) := by
  let μ := fun m => Measure.pi (fun j => (laws (tags m j)).law)
  let row := fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)
  let E : Set (Fin (n + 1) → (Fin w → ℝ)) :=
    {x | ‖chronologicalRowResidual row n x‖ < a * Real.sqrt (((w - n : ℕ) : ℝ) / w)}
  have hE : MeasurableSet E := measurableSet_lt (chronologicalRowResidual_measurable row
    (fun m => (physicalOriginalRow_continuous _ (θ m) (D m)).measurable) n).norm measurable_const
  have hMP := finiteHistoryPrefix_measurePreserving μ hn
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  change (Measure.pi (fun i : Fin N => μ i.val)).real (finiteHistoryPrefix hn ⁻¹' E) ≤ _
  rw [show (Measure.pi (fun i : Fin N => μ i.val)).real (finiteHistoryPrefix hn ⁻¹' E) =
    (Measure.pi (fun i : Fin (n + 1) => μ i.val)).real E from hEq]
  exact hSmall.chronological_original_row_probability hw tags θ hθ D n

end PeriodicBands
