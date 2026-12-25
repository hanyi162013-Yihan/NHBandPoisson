module

public import NHBandPoisson.ConditionedObservationLaw

/-! A conditional input law has the same default at zero-probability
events as the conditional observation law. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

open scoped Classical in
def conditionalInputLaw (μ : Measure Ω) (E : Set Ω) : Measure Ω :=
  if μ E=0 then μ else cond μ E

instance (μ : Measure Ω) [IsProbabilityMeasure μ] (E : Set Ω) :
    IsProbabilityMeasure (conditionalInputLaw μ E) := by
  by_cases h : μ E=0
  · simpa only [conditionalInputLaw,ite_eq_left h] using (inferInstanceAs (IsProbabilityMeasure μ))
  · simpa only [conditionalInputLaw,ite_eq_right h] using (cond_isProbabilityMeasure h)

theorem observationLaw_conditionalInputLaw_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : Ω→X} (hF : Measurable F) (E : Set Ω) :
    observationLaw (conditionalInputLaw μ E) hF=conditionedObservationLaw μ hF E := by
  apply ProbabilityMeasure.toMeasure_injective
  by_cases h : μ E=0
  · simp [conditionalInputLaw,conditionedObservationLaw,h]
  · rw [conditionedObservationLaw_toMeasure_of_ne_zero μ hF h]
    change (conditionalInputLaw μ E).map F=(cond μ E).map F
    rw [conditionalInputLaw,ite_eq_right h]

theorem ae_mem_cond_of_measurableSet (μ : Measure Ω) {E : Set Ω} (hE : MeasurableSet E) :
    ∀ᵐ x ∂cond μ E,x∈E := by
  rw [ae_iff]
  change (cond μ E) Eᶜ=0
  rw [cond_apply hE,inter_compl_self,measure_empty,mul_zero]

theorem ae_mem_conditionalInputLaw_of_nonzero (μ : Measure Ω) {E : Set Ω}
    (hE : MeasurableSet E) (h : μ E≠0) :
    ∀ᵐ x ∂conditionalInputLaw μ E,x∈E := by
  rw [conditionalInputLaw,ite_eq_right h]
  exact ae_mem_cond_of_measurableSet μ hE

end NHBandPoisson
