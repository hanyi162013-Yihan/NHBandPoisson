module

public import PeriodicBands.ConditionalOrthogonalRow
public import PeriodicBands.ChronologicalProjectionHistory

/-! # Original-law chronological row tests at their dimension-dependent scale -/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem OriginalOrthogonalRowBound.chronological_original_row_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a) {w : ℕ} (hw : 0 < w)
    (tags : ℕ → Fin w → F) (θ : ℕ → Fin w → ℝ) (hθ : ∀ n j, θ n j ∈ Set.Icc ell L)
    (D : ℕ → Fin w → ℂ) (n : ℕ) :
    (Measure.pi (fun i : Fin (n + 1) => Measure.pi (fun j => (laws (tags i.val j)).law))).real
      {x | ‖greedyProjectionResidual
        (chronologicalProjection (fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)) n (finitePrefix x))
        (physicalOriginalRow (w : ℝ) (θ n) (D n) (x (Fin.last n)))‖ <
          a * Real.sqrt (((w - n : ℕ) : ℝ) / w)} ≤ 3 * Real.exp (-a * (w - n : ℕ)) := by
  let μ := fun m => Measure.pi (fun j => (laws (tags m j)).law)
  let row := fun m => physicalOriginalRow (w : ℝ) (θ m) (D m)
  let R := fun x : Fin n → (Fin w → ℝ) => (1 - chronologicalProjection row n x)
  have hRow : ∀ m, Measurable (row m) := fun m => (physicalOriginalRow_continuous _ (θ m) (D m)).measurable
  have hRMeas : Measurable R := measurable_const.sub (chronologicalProjection_measurable row hRow n)
  let E : Set ((Fin n → (Fin w → ℝ)) × (Fin w → ℝ)) :=
    {z | ‖R z.1 (row n z.2)‖ < a * Real.sqrt (((w - n : ℕ) : ℝ) / w)}
  have hE : MeasurableSet E := physical_projection_trial_measurableSet _ (θ n) (D n) R hRMeas _
  have hBound := hSmall.independent_outside_projection (Measure.pi (fun i : Fin n => μ i.val))
    (by exact_mod_cast hw : (0 : ℝ) < w) w (tags n) (θ n) (hθ n) (D n) R hRMeas
    (ae_of_all _ (fun x => (chronologicalProjection_is_projection row n x).one_sub)) (w - n)
    (ae_of_all _ (fun x => chronologicalProjection_complement_finrank_ge row n x))
  have hMP := prefixLastPair_measurePreserving μ n
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  change (Measure.pi (fun i : Fin (n + 1) => μ i.val)).real (prefixLastPair ⁻¹' E) ≤ _
  rw [show (Measure.pi (fun i : Fin (n + 1) => μ i.val)).real (prefixLastPair ⁻¹' E) =
    ((Measure.pi (fun i : Fin n => μ i.val)).prod (μ n)).real E from hEq]
  exact hBound

end PeriodicBands
