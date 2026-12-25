module

public import PeriodicBands.OriginalArrayTranspose

/-! # Independent nonidentical entry laws under arbitrary row and column orderings -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem original_array_reindex_measurePreserving {ι ι' κ κ' Ω : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [MeasurableSpace Ω]
    (μ : ι → κ → Measure Ω) [∀ i j, IsProbabilityMeasure (μ i j)]
    (rows : ι' ≃ ι) (cols : κ' ≃ κ) :
    MeasurePreserving (fun x : ι → κ → Ω => fun i j => x (rows i) (cols j))
      (Measure.pi (fun i => Measure.pi (μ i)))
      (Measure.pi (fun i => Measure.pi (fun j => μ (rows i) (cols j)))) := by
  have hFlat := independent_rows_uncurry_measurePreserving (fun p : ι × κ => μ p.1 p.2)
  have hPerm := measurePreserving_piCongrLeft (fun p : ι × κ => μ p.1 p.2) (Equiv.prodCongr rows cols)
  have hCurry := independent_rows_curry_measurePreserving (fun p : ι' × κ' => μ (rows p.1) (cols p.2))
  exact hCurry.comp (hPerm.symm.comp hFlat)

end PeriodicBands
