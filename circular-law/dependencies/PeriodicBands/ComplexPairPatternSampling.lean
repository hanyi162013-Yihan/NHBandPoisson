module

public import PeriodicBands.SelectivePairSampling
public import PeriodicBands.EventSelectorSampling

/-! # Exact selective-pair and event-selector laws for nonidentical coordinates -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem selective_complex_pair_pattern_measurePreserving {ι : Type*} [Fintype ι]
    (μ : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (μ i)]
    (E : Set (ℂ × ℂ)) (hE : MeasurableSet E) (hSymm : Prod.swap ⁻¹' E = E) :
    MeasurePreserving (selectiveComplexPairVectorSample (ι := ι) E)
      ((Measure.pi (fun i => (μ i).prod (μ i))).prod (EllipticLaw.subsetSamplingMeasure fairChoiceParameter))
      (Measure.pi μ) := by
  have hSplit := measurePreserving_arrowProdEquivProdArrow (ℂ × ℂ) Bool ι
    (fun i => (μ i).prod (μ i)) (fun _ => bernoulliMeasure true false fairChoiceParameter)
  exact (measurePreserving_pi _ _ (fun i =>
    selective_complex_pair_sample_measurePreserving (μ i) E hE hSymm)).comp hSplit.symm

theorem event_selector_pattern_measurePreserving {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : ι → Measure Ω) [∀ i, IsProbabilityMeasure (μ i)] (E : Set Ω) (hE : MeasurableSet E) :
    MeasurePreserving (fun x : ι → Ω => fun i => eventSelector E (x i))
      (Measure.pi μ) (Measure.pi (fun i => bernoulliMeasure true false (eventSelectorParameter (μ i) E))) :=
  measurePreserving_pi _ _ (fun i => event_selector_measurePreserving (μ i) E hE)

end PeriodicBands
