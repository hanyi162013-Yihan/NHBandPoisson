module

public import NHBandPoisson.ConditionedObservationLaw

/-! Applying a measurable transformation commutes with observing
a law conditioned on a source event, including the zero-mass fallback. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson

theorem map_conditionedObservationLaw {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → X} (hF : Measurable F)
    (E : Set Ω) {T : X → Y} (hT : Measurable T) :
    (conditionedObservationLaw μ hF E).map T =
      conditionedObservationLaw μ (hT.comp hF) E := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map]
  by_cases hE : μ E = 0
  · simp only [conditionedObservationLaw, hE, ne_eq, not_true_eq_false, dite_false]
    change (μ.map F).map T = μ.map (T ∘ F)
    exact Measure.map_map hT hF
  · rw [conditionedObservationLaw_toMeasure_of_ne_zero μ hF hE,
      conditionedObservationLaw_toMeasure_of_ne_zero μ (hT.comp hF) hE, Measure.map_map hT hF]

theorem observationLaw_conditionedIdentity {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → X} (hF : Measurable F) (E : Set Ω) :
    observationLaw (conditionedObservationLaw μ measurable_id E : Measure Ω) hF =
      conditionedObservationLaw μ hF E :=
  map_conditionedObservationLaw μ measurable_id E hF

end NHBandPoisson
