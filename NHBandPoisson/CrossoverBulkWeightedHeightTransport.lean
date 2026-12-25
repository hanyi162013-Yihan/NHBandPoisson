module

public import NHBandPoisson.CrossoverCenterRetainedOrdinaryMeasure

/-! Restore the angular heights and the independent Haar anchor in the
weighted increment change of measure. The auxiliary measure may contain
the radial and positive coordinates. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "Y[" k "," l "]" => Fin (l+1)→G[k]

theorem map_crossoverBulkWeightedHeight_prod {S : Type*} [MeasurableSpace S]
    {k l : ℕ} (κ : Measure S) [SFinite κ]
    (ν : Measure Y[k,l]) [SFinite ν] {T : Y[k,l]→Y[k,l]} (hT : Measurable T)
    {D : Y[k,l]→ℝ≥0∞} (hD : Measurable D) {c : ℝ≥0∞}
    (hMap : (ginibreClosedHaarIncrementMeasure k l).withDensity D=c • ν.map T) :
    let H := complexUnitaryHaar (Fin k)
    let μ := Measure.pi (fun _ : Fin (l+1) ↦ H)
    let F (p : S×(G[k]×Y[k,l])) := (p.1,ginibreClosedHeightReadout p.2.1 (T p.2.2))
    (κ.prod μ).withDensity (fun p ↦ D (ginibreCyclicHeightIncrements p.2)) =
      c • (κ.prod (H.prod ν)).map F := by
  intro H μ F
  let R (p : G[k]×Y[k,l]) := ginibreClosedHeightReadout p.1 p.2
  have hR : Measurable R := measurable_ginibreClosedHeightReadout l
  have hRMap := map_ginibreClosedHeightReadout_closedHaar_withDensity k l D hD
  change (H.prod ((ginibreClosedHaarIncrementMeasure k l).withDensity D)).map R =
    μ.withDensity (D ∘ ginibreCyclicHeightIncrements) at hRMap
  have hA : Measurable (D ∘ ginibreCyclicHeightIncrements) :=
    hD.comp measurable_ginibreCyclicHeightIncrements
  change (κ.prod μ).withDensity (fun p ↦ (D ∘ ginibreCyclicHeightIncrements) p.2)=_
  rw [← prod_withDensity_right hA,← hRMap,hMap,Measure.prod_smul_right,Measure.map_smul _ hR.aemeasurable]
  have hH : H.prod (ν.map T)=(H.prod ν).map (Prod.map id T) := by
    rw [← Measure.map_prod_map H ν measurable_id hT,Measure.map_id]
  rw [hH,Measure.map_map hR (measurable_id.prodMap hT),Measure.prod_smul_right]
  congr 1
  symm
  change (κ.prod (H.prod ν)).map (Prod.map id (R ∘ Prod.map id T))=_
  rw [← Measure.map_prod_map κ (H.prod ν) measurable_id (hR.comp (measurable_id.prodMap hT)),
    Measure.map_id]

theorem integral_crossoverBulkWeightedHeight_prod {S : Type*} [MeasurableSpace S]
    {k l : ℕ} (κ : Measure S) [SFinite κ]
    (ν : Measure Y[k,l]) [SFinite ν] {T : Y[k,l]→Y[k,l]} (hT : Measurable T)
    {D : Y[k,l]→ℝ≥0∞} (hD : Measurable D) {c : ℝ≥0∞}
    (hMap : (ginibreClosedHaarIncrementMeasure k l).withDensity D=c • ν.map T)
    (F : S×Y[k,l]→ℂ) (hF : Measurable F) :
    let H := complexUnitaryHaar (Fin k)
    let μ := Measure.pi (fun _ : Fin (l+1) ↦ H)
    (∫ p,F p ∂(κ.prod μ).withDensity (fun p ↦ D (ginibreCyclicHeightIncrements p.2))) =
      c.toReal • ∫ p : S×(G[k]×Y[k,l]),
        F (p.1,ginibreClosedHeightReadout p.2.1 (T p.2.2)) ∂κ.prod (H.prod ν) := by
  intro H μ
  have hRead : Measurable (fun p : S×(G[k]×Y[k,l]) ↦
      (p.1,ginibreClosedHeightReadout p.2.1 (T p.2.2))) :=
    measurable_id.prodMap ((measurable_ginibreClosedHeightReadout l).comp (measurable_id.prodMap hT))
  rw [map_crossoverBulkWeightedHeight_prod κ ν hT hD hMap,integral_smul_measure,
    integral_map hRead.aemeasurable hF.aestronglyMeasurable]

end NHBandPoisson
