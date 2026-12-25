module

public import NHBandPoisson.DiscreteLabelsFromAugmentedWeak
public import NHBandPoisson.ObservationVariationWeakLimit

/-! When an observation law is uniformly close on events to a product
with a fixed factor, arbitrary measurable readouts of that fixed factor
can be adjoined to the weak limit and used for conditioning. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

set_option maxHeartbeats 10500000 in
theorem tendsto_discreteLabelLaw_of_approximateFixedFactor
    {X Y K J : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K] [DiscreteMeasurableSpace K]
    [TopologicalSpace J] [DiscreteTopology J] [Countable J] [MeasurableSpace J] [BorelSpace J] [DiscreteMeasurableSpace J]
    (H : ℕ → ProbabilityMeasure (X × Y))
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X) (hWeak : Tendsto P atTop (𝓝 Q))
    (R : ProbabilityMeasure Y)
    (hVar : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ E : Set (X × Y), MeasurableSet E →
      |(H n : Measure (X × Y)).real E - ((P n).prod R : Measure (X × Y)).real E| < ε)
    {c : X → K} (hc : Continuous c) {f : Y → J} (hf : Measurable f) :
    let U := Prod.map c f
    let hU := hc.measurable.prodMap hf
    let ν : Measure (X × Y) := Q.prod R
    TendstoUniformly (fun n E ↦ ((H n : Measure (X × Y)).map U).real E) (fun E ↦ (ν.map U).real E) atTop ∧
    ∀ E : Set (K × J), 0 < ν.real (U ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (H n : Measure (X × Y)).real (U ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (H n : Measure (X × Y)) (measurable_id.prodMk hU) (U ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E))) := by
  intro U hU ν
  let Z := (X × Y) × (K × J)
  let A (x : X) := (x, c x)
  let B (y : Y) := (y, f y)
  let T (p : (X × K) × (Y × J)) : Z := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  let L (p : X × Y) : Z := (p, U p)
  have hAC : Continuous A := continuous_id.prodMk hc
  have hB : Measurable B := measurable_id.prodMk hf
  have hTC : Continuous T :=
    ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  have hL : Measurable L := measurable_id.prodMk hU
  have hMap (S : ProbabilityMeasure X) :
      observationLaw ((S.prod R : ProbabilityMeasure (X × Y)) : Measure (X × Y)) hL =
        (((S.map A).prod (R.map B)).map T) := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((S : Measure X).prod (R : Measure Y)).map L =
      (((S : Measure X).map A).prod ((R : Measure Y).map B)).map T
    rw [Measure.map_prod_map _ _ hAC.measurable hB, Measure.map_map hTC.measurable (hAC.measurable.prodMap hB)]
    rfl
  have hA := (ProbabilityMeasure.continuous_map hAC).continuousAt.tendsto.comp hWeak
  have hProdC : Continuous (fun S : ProbabilityMeasure (X × K) ↦ S.prod (R.map B)) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_const)
  have hProdWeak := hProdC.continuousAt.tendsto.comp hA
  have hLifted := (ProbabilityMeasure.continuous_map hTC).continuousAt.tendsto.comp hProdWeak
  have hProduct : Tendsto (fun n ↦ observationLaw ((P n).prod R : Measure (X × Y)) hL) atTop
      (𝓝 (observationLaw ν hL)) := by
    change Tendsto (fun n ↦ (((P n).map A).prod (R.map B)).map T) atTop
      (𝓝 (((Q.map A).prod (R.map B)).map T)) at hLifted
    rw [← hMap Q] at hLifted
    exact hLifted.congr fun n ↦ (hMap (P n)).symm
  have hLabeled : Tendsto (fun n ↦ observationLaw (H n : Measure (X × Y)) hL) atTop
      (𝓝 (observationLaw ν hL)) := by
    apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation _ _ _ hProduct
    intro ε hε
    filter_upwards [hVar ε hε] with n hn E hE
    change |((H n : Measure (X × Y)).map L).real E - (((P n).prod R : Measure (X × Y)).map L).real E| < ε
    rw [map_measureReal_apply hL hE, map_measureReal_apply hL hE]
    exact hn _ (hL hE)
  exact tendsto_discreteLabelLaw_of_augmented_weak H (Q.prod R) hU hLabeled

end NHBandPoisson
