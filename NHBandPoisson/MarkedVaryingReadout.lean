module

public import NHBandPoisson.WeakConvergenceVaryingReadout
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! A varying readout of the second coordinate leaves a limiting
independent first coordinate unchanged in the product law. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem probabilityMeasure_map_comp {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : ProbabilityMeasure A) {f : A → B} {g : B → C} (hf : Measurable f) (hg : Measurable g) :
    (P.map f).map g = P.map (g ∘ f) :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map hg hf)

theorem probabilityMeasure_map_prodAssoc {A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (P : ProbabilityMeasure A) (Q : ProbabilityMeasure B) (R : ProbabilityMeasure C) :
    ((P.prod Q).prod R).map MeasurableEquiv.prodAssoc = P.prod (Q.prod R) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod]
  exact (measurePreserving_prodAssoc (P : Measure A) (Q : Measure B) (R : Measure C)).map_eq

theorem tendsto_probabilityMeasure_map_prod_of_varying_readout
    {M X Y : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [CompleteSpace M]
    [SecondCountableTopology M] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {P : ℕ → ProbabilityMeasure (M × X)} {G : ProbabilityMeasure M} {Q : ProbabilityMeasure X}
    (hP : Tendsto P atTop (𝓝 (G.prod Q)))
    (F : ℕ → X → Y) (hF : ∀ n, Measurable (F n)) (F₀ : X → Y) (hF₀ : Continuous F₀)
    (hSeq : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop → ∀ {x : ℕ → X} {x₀ : X},
      Tendsto x atTop (𝓝 x₀) → Tendsto (fun n ↦ F (ψ n) (x n)) atTop (𝓝 (F₀ x₀))) :
    Tendsto (fun n ↦ (P n).map (Prod.map id (F n))) atTop (𝓝 (G.prod (Q.map F₀))) := by
  have h := tendsto_probabilityMeasure_map_of_varying_readout hP
    (fun n ↦ Prod.map (id : M → M) (F n)) (fun n ↦ measurable_id.prodMap (hF n))
    (Prod.map id F₀) (continuous_id.prodMap hF₀) (fun ψ hψ x x₀ hx ↦
      (continuous_fst.continuousAt.tendsto.comp hx).prodMk_nhds
        (hSeq ψ hψ (continuous_snd.continuousAt.tendsto.comp hx)))
  rw [← ProbabilityMeasure.map_prod_map _ _ measurable_id hF₀.measurable,
    show G.map id = G from ProbabilityMeasure.toMeasure_injective Measure.map_id] at h
  exact h

end NHBandPoisson
