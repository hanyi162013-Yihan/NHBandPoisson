module

public import NHBandPoisson.PlanarVagueMeasureEmbedding
public import NHBandPoisson.PlanarPoissonIndependentImages

/-! The product law of Poisson restrictions holds in the full
vague configuration spaces with their Borel sigma algebras. -/

@[expose] public section

open MeasureTheory Set

namespace NHBandPoisson.PlanarPoissonSample

theorem map_law_restrictedConfigurations_eq_pi_of_areaDisjoint {I : Type*} [Fintype I]
    (B : I → Set ℂ) (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (hDis : ∀ i j, i≠j → volume (B i∩B j)=0) :
    law.map (fun x i ↦ restrictedConfiguration (B i) x) =
      Measure.pi (fun i ↦ (FinitePlanarPoisson.windowLaw (B i) (hBb i):Measure PlanarVagueMeasure)) := by
  have hM := PlanarVagueMeasure.measurableEmbedding_measureFamily I
  have hg : Measurable (fun x i ↦ restrictedConfiguration (B i) x) :=
    Measurable.of_eval fun i ↦ measurable_restrictedConfiguration (hB i) (hBb i)
  let ν (i : I) := (FinitePlanarPoisson.windowLaw (B i) (hBb i):Measure PlanarVagueMeasure)
  have : ∀ i, IsProbabilityMeasure ((ν i).map PlanarVagueMeasure.measure) := fun i ↦
    (Measure.isProbabilityMeasure_map_iff PlanarVagueMeasure.measurable_measure.aemeasurable).mpr inferInstance
  apply hM.map_injective
  rw [Measure.map_map hM.measurable hg,
    Measure.pi_map_pi (fun i ↦ PlanarVagueMeasure.measurable_measure.aemeasurable (μ:=ν i))]
  exact map_law_restrictedMeasures_eq_pi_of_areaDisjoint B hB hBb hDis

end NHBandPoisson.PlanarPoissonSample
