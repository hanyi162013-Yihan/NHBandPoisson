module

public import NHBandPoisson.FiniteObservationAtoms
public import NHBandPoisson.FiniteObservationVagueTopology
public import NHBandPoisson.LocallyFiniteVagueBorelMass

/-! Pushing a finite Borel observation through a measurable map
takes each finitely enumerated atom to its image. -/

@[expose] public section

noncomputable section

open Function MeasureTheory

namespace NHBandPoisson.FiniteBorelObservation

def pushforward {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (g : X → Y) (M : FiniteBorelObservation X) : FiniteBorelObservation Y :=
  ⟨M.finiteMeasure.map g⟩

theorem pushforward_id {X : Type*} [MeasurableSpace X] (M : FiniteBorelObservation X) :
    pushforward id M = M := by
  have h : (pushforward id M).finiteMeasure = M.finiteMeasure := by
    apply FiniteMeasure.toMeasure_injective
    exact Measure.map_id
  exact congrArg FiniteBorelObservation.mk h

theorem pushforward_ofAtoms {X Y I : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T1Space X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T1Space Y]
    {g : X → Y} (hg : Measurable g) (S : Finset I) (x : I → X) :
    pushforward g (ofAtoms S x) = ofAtoms S (g ∘ x) := by
  apply isEmbedding_finiteMeasure.injective
  apply FiniteMeasure.toMeasure_injective
  change (∑ i ∈ S, Measure.dirac (x i)).map g = ∑ i ∈ S, Measure.dirac (g (x i))
  rw [Measure.map_finset_sum hg.aemeasurable]
  simp only [Measure.map_dirac' hg]

theorem measurable_pushforward {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X]
    [TopologicalSpace.PseudoMetrizableSpace X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    {g : X → Y} (hg : Measurable g) :
    Measurable (pushforward g : FiniteBorelObservation X → FiniteBorelObservation Y) := by
  apply measurable_of_measurable_underlying_measure
  exact (Measure.measurable_map _ hg).comp
    (LocallyFiniteBorelObservation.measurable_measure.comp continuous_finite.measurable)

end NHBandPoisson.FiniteBorelObservation
