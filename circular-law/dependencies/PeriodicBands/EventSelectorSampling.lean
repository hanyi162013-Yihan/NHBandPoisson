module

public import PeriodicBands.IndependentSelectorRetention

/-! # Independent event indicators have the exact Bernoulli product law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

def eventSelector {Ω : Type*} (E : Set Ω) (x : Ω) : Bool := by
  classical
  exact if x ∈ E then true else false

def eventSelectorParameter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (E : Set Ω) : unitInterval :=
  ⟨μ.real E, measureReal_nonneg, measureReal_le_one⟩

theorem event_selector_measurePreserving {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (hE : MeasurableSet E) :
    MeasurePreserving (eventSelector E) μ (bernoulliMeasure true false (eventSelectorParameter μ E)) := by
  classical
  have hMeas : Measurable (eventSelector E) := Measurable.ite hE measurable_const measurable_const
  refine ⟨hMeas, Measure.ext_of_singleton (fun b => ?_)⟩
  letI : IsProbabilityMeasure (Measure.map (eventSelector E) μ) :=
    (Measure.isProbabilityMeasure_map_iff hMeas.aemeasurable).mpr inferInstance
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  change (Measure.map (eventSelector E) μ).real {b} =
    (bernoulliMeasure true false (eventSelectorParameter μ E)).real {b}
  have hMap : (Measure.map (eventSelector E) μ).real {b} = μ.real ((eventSelector E) ⁻¹' {b}) := by
    rw [measureReal_def, Measure.map_apply hMeas (measurableSet_singleton b)]
    rfl
  rw [hMap, bernoulliMeasure_real_apply _ (measurableSet_singleton b)]
  cases b
  · have hSet : (eventSelector E) ⁻¹' {false} = Eᶜ := by ext x; simp [eventSelector]
    rw [hSet, measureReal_compl hE, probReal_univ]
    simp [eventSelectorParameter, unitInterval.coe_toNNReal]
  · have hSet : (eventSelector E) ⁻¹' {true} = E := by ext x; simp [eventSelector]
    rw [hSet]
    simp [eventSelectorParameter, unitInterval.coe_toNNReal]

theorem event_selector_vector_measurePreserving {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) (hE : MeasurableSet E) :
    MeasurePreserving (fun x : ι → Ω => fun i => eventSelector E (x i))
      (Measure.pi (fun _ : ι => μ)) (EllipticLaw.subsetSamplingMeasure (eventSelectorParameter μ E)) :=
  measurePreserving_pi _ _ (fun _ => event_selector_measurePreserving μ E hE)

end PeriodicBands
