module

public import NHBandPoisson.CrossoverSpatialAngularRegularHaar

/-! Retain the independent Haar anchor when passing from the closed
increment law back to the angular heights. -/

@[expose] public noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "Increments[" k "," l "]" => (Fin (l+1) → G[k])

theorem measurePreserving_ginibreClosedHeightReadout_closedHaar (k l : ℕ) :
    MeasurePreserving (fun p : G[k] × Increments[k,l] ↦ ginibreClosedHeightReadout p.1 p.2)
      ((complexUnitaryHaar (Fin k)).prod (ginibreClosedHaarIncrementMeasure k l))
      (Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar (Fin k))) := by
  let μ := complexUnitaryHaar (Fin k)
  let P := Measure.pi (fun _ : Fin l ↦ μ)
  let c := @ginibreClosedIncrements (G[k]) _ l
  let f : G[k] × Increments[k,l] → Increments[k,l] := fun p ↦ ginibreClosedHeightReadout p.1 p.2
  have hc : Measurable c := measurable_ginibreClosedIncrements l
  have hf : Measurable f := measurable_ginibreClosedHeightReadout l
  refine ⟨hf,?_⟩
  change (μ.prod (P.map c)).map f = _
  have hProd : μ.prod (P.map c) = (μ.prod P).map (Prod.map id c) := by
    rw [← Measure.map_prod_map μ P measurable_id hc,Measure.map_id]
  rw [hProd,Measure.map_map hf (measurable_id.prodMap hc)]
  exact (measurePreserving_ginibreClosedHaarHeightReadout μ l).map_eq

theorem integral_ginibreClosedHeightReadout_closedHaar (k l : ℕ)
    (f : Increments[k,l] → ℂ) (hf : Measurable f) :
    (∫ y,f y ∂Measure.pi (fun _ : Fin (l+1) ↦ complexUnitaryHaar (Fin k))) =
      ∫ z : G[k] × Increments[k,l],f (ginibreClosedHeightReadout z.1 z.2)
        ∂(complexUnitaryHaar (Fin k)).prod (ginibreClosedHaarIncrementMeasure k l) := by
  have h := measurePreserving_ginibreClosedHeightReadout_closedHaar k l
  rw [← h.map_eq]
  exact integral_map h.measurable.aemeasurable hf.aestronglyMeasurable

end NHBandPoisson
