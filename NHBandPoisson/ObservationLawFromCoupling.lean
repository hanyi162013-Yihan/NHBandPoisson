module

public import NHBandPoisson.WeakObservationLawStability

/-! Exact marginals transfer almost-sure convergence on a coupling
to weak convergence of the original observation laws. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Function
open scoped Topology

namespace NHBandPoisson

theorem tendsto_observationLaw_of_measurePreserving_coupling
    {S X Y : Type*} {A : ℕ → Type*}
    [MeasurableSpace S] [MeasurableSpace Y] [∀ n, MeasurableSpace (A n)]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (P : Measure S) [IsProbabilityMeasure P]
    (μ : ∀ n, Measure (A n)) [∀ n, IsProbabilityMeasure (μ n)] (ν : Measure Y) [IsProbabilityMeasure ν]
    {π : ∀ n, S → A n} {τ : S → Y}
    (hπ : ∀ n, MeasurePreserving (π n) P (μ n)) (hτ : MeasurePreserving τ P ν)
    {F : ∀ n, A n → X} {G : Y → X} (hF : ∀ n, Measurable (F n)) (hG : Measurable G)
    (hAS : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p)))) :
    Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 (observationLaw ν hG)) := by
  have hA n : observationLaw P ((hF n).comp (hπ n).measurable) = observationLaw (μ n) (hF n) := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (F n ∘ π n) = _
    rw [← Measure.map_map (hF n) (hπ n).measurable, (hπ n).map_eq]
    rfl
  have hB : observationLaw P (hG.comp hτ.measurable) = observationLaw ν hG := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (G ∘ τ) = _
    rw [← Measure.map_map hG hτ.measurable, hτ.map_eq]
    rfl
  have h := tendsto_observationLaw_of_ae_tendsto P (fun n ↦ (hF n).comp (hπ n).measurable)
    (hG.comp hτ.measurable) hAS
  simpa only [hA, hB] using h

end NHBandPoisson
