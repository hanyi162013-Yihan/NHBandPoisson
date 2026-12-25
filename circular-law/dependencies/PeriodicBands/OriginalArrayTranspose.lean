module

public import PeriodicBands.OriginalRowArrayLaw
public import PeriodicBands.OriginalCoordinateSelection

/-! # Transposing an original nonidentical independent entry array

Flattening, permuting coordinate labels, and currying give the exact
transposed product law, with no identical-distribution assumption.
-/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem independent_rows_curry_measurePreserving {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] (μ : ι × κ → Measure Ω) [∀ p, SigmaFinite (μ p)] :
    MeasurePreserving (Function.curry : (ι × κ → Ω) → (ι → κ → Ω))
      (Measure.pi μ) (Measure.pi (fun i => Measure.pi (fun j => μ (i, j)))) := by
  have h : MeasurePreserving (MeasurableEquiv.curry ι κ Ω).symm
      (Measure.pi (fun i => Measure.pi (fun j => μ (i, j)))) (Measure.pi μ) :=
    independent_rows_uncurry_measurePreserving μ
  exact h.symm

theorem original_array_transpose_measurePreserving {ι κ Ω : Type*} [Fintype ι] [Fintype κ]
    [MeasurableSpace Ω] (μ : ι → κ → Measure Ω) [∀ i j, IsProbabilityMeasure (μ i j)] :
    MeasurePreserving (fun x : ι → κ → Ω => fun j i => x i j)
      (Measure.pi (fun i => Measure.pi (μ i))) (Measure.pi (fun j => Measure.pi (fun i => μ i j))) := by
  have hFlat := independent_rows_uncurry_measurePreserving (fun p : ι × κ => μ p.1 p.2)
  have hSwap := measurePreserving_piCongrLeft (fun p : ι × κ => μ p.1 p.2) (Equiv.prodComm κ ι)
  have hCurry := independent_rows_curry_measurePreserving (fun p : κ × ι => μ p.2 p.1)
  exact hCurry.comp (hSwap.symm.comp hFlat)

end PeriodicBands
