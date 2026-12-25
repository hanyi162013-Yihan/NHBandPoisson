module

public import PeriodicBands.OmittedRowProjection
public import PeriodicBands.ConditionalOrthogonalRow
public import PeriodicBands.FinitePrefixSampling

/-! # Each rectangular row tested after all other rows are revealed -/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def omittedRowPair {Ω : Type*} {k : ℕ} (i : Fin (k + 1)) (x : Fin (k + 1) → Ω) :
    (Fin k → Ω) × Ω := (fun j => x (i.succAbove j), x i)

theorem omittedRowPair_measurePreserving {Ω : Type*} [MeasurableSpace Ω] {k : ℕ}
    (μ : Fin (k + 1) → Measure Ω) [∀ j, IsProbabilityMeasure (μ j)] (i : Fin (k + 1)) :
    MeasurePreserving (omittedRowPair (Ω := Ω) i) (Measure.pi μ)
      ((Measure.pi (fun j => μ (i.succAbove j))).prod (μ i)) := by
  have hSplit := measurePreserving_piFinSuccAbove μ i
  have h := (Measure.measurePreserving_swap (μ := μ i)
    (ν := Measure.pi (fun j => μ (i.succAbove j)))).comp hSplit
  exact h

theorem OriginalOrthogonalRowBound.omitted_row_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a) {w k : ℕ} (hw : 0 < w)
    (tags : Fin (k + 1) → Fin w → F) (θ : Fin (k + 1) → Fin w → ℝ)
    (hθ : ∀ i j, θ i j ∈ Set.Icc ell L) (D : Matrix (Fin (k + 1)) (Fin w) ℂ) (i : Fin (k + 1)) :
    (Measure.pi (fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law))).real
      {x | ‖greedyProjectionResidual
        (fullOmittedRowProjection (fun i => physicalOriginalRow (w : ℝ) (θ i) (D i)) i x)
        (physicalOriginalRow (w : ℝ) (θ i) (D i) (x i))‖ <
          a * Real.sqrt (((w - k : ℕ) : ℝ) / w)} ≤ 3 * Real.exp (-a * (w - k : ℕ)) := by
  let row := fun i => physicalOriginalRow (w : ℝ) (θ i) (D i)
  let μ := fun i : Fin (k + 1) => Measure.pi (fun j => (laws (tags i j)).law)
  let ν := Measure.pi (fun j => μ (i.succAbove j))
  let R := fun y : Fin k → Fin w → ℝ => 1 - omittedRowProjection row i y
  have hRow : ∀ j, Measurable (row j) := fun j => (physicalOriginalRow_continuous _ _ _).measurable
  have hR : Measurable R := measurable_const.sub (omittedRowProjection_measurable row hRow i)
  let E : Set ((Fin k → Fin w → ℝ) × (Fin w → ℝ)) :=
    {z | ‖R z.1 (physicalOriginalRow (w : ℝ) (θ i) (D i) z.2)‖ < a * Real.sqrt (((w - k : ℕ) : ℝ) / w)}
  have hE : MeasurableSet E := physical_projection_trial_measurableSet _ _ _ R hR _
  have hMP := omittedRowPair_measurePreserving μ i
  have hEq := congrArg ENNReal.toReal (hMP.measure_preimage hE.nullMeasurableSet)
  have hEvent : {x : Fin (k + 1) → Fin w → ℝ | ‖greedyProjectionResidual (fullOmittedRowProjection row i x)
      (row i (x i))‖ < a * Real.sqrt (((w - k : ℕ) : ℝ) / w)} = omittedRowPair i ⁻¹' E := by
    ext x
    rfl
  rw [hEvent, show (Measure.pi μ).real (omittedRowPair i ⁻¹' E) = (ν.prod (μ i)).real E from hEq]
  exact hSmall.independent_outside_projection ν (by exact_mod_cast hw) w (tags i) (θ i) (hθ i) (D i)
    R hR (ae_of_all _ (fun y => (omittedRowProjection_is_projection row i y).one_sub)) (w - k)
    (ae_of_all _ (fun y => omittedRowProjection_complement_finrank row i y))

end PeriodicBands
