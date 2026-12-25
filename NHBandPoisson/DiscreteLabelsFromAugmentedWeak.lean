module

public import NHBandPoisson.DiscreteObservationConditioning

/-! Weak convergence after adjoining a discrete label is enough for total
variation of the label and weak conditioning on any positive label event. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

set_option maxHeartbeats 7000000 in
theorem tendsto_discreteLabelLaw_of_augmented_weak
    {Y K : Type*}
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K]
    [DiscreteMeasurableSpace K] [BorelSpace (Y × K)]
    (P : ℕ → ProbabilityMeasure Y) (Q : ProbabilityMeasure Y) {U : Y → K} (hU : Measurable U)
    (hWeak : Tendsto (fun n ↦ observationLaw (P n : Measure Y) (measurable_id.prodMk hU)) atTop
      (𝓝 (observationLaw (Q : Measure Y) (measurable_id.prodMk hU)))) :
    TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E)
      (fun E ↦ ((Q : Measure Y).map U).real E) atTop ∧
    ∀ E : Set K, 0 < (Q : Measure Y).real (U ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (U ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y) (measurable_id.prodMk hU) (U ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw (Q : Measure Y) (measurable_id.prodMk hU) (U ⁻¹' E))) := by
  let F (y : Y) := (y, U y)
  have hF : Measurable F := measurable_id.prodMk hU
  let A n := observationLaw (P n : Measure Y) hF
  let B := observationLaw (Q : Measure Y) hF
  have hL : Tendsto (fun n ↦ (A n).map Prod.snd) atTop (𝓝 (B.map Prod.snd)) :=
    (ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hWeak
  have hMap (R : ProbabilityMeasure Y) :
      ((observationLaw (R : Measure Y) hF).map Prod.snd : Measure K) = (R : Measure Y).map U := by
    change (((R : Measure Y).map F).map Prod.snd) = _
    exact Measure.map_map measurable_snd hF
  have hTV : TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E)
      (fun E ↦ ((Q : Measure Y).map U).real E) atTop := by
    have h' := tendstoUniformly_measureReal_of_weak_discrete (fun n ↦ (A n).map Prod.snd) (B.map Prod.snd) hL
    simpa only [A, B, hMap] using h'

  refine ⟨hTV, ?_⟩
  intro E hPos
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  have hProb (R : ProbabilityMeasure Y) : ((R : Measure Y).map U).real E = (R : Measure Y).real (U ⁻¹' E) :=
    map_measureReal_apply hU hE
  have hMass := hTV.tendsto_at E
  simp_rw [hProb] at hMass
  refine ⟨hMass.eventually (Ioi_mem_nhds hPos), ?_⟩
  let D : Set (Y × K) := Prod.snd ⁻¹' E
  have hD : IsClopen D := (isClopen_discrete E).preimage continuous_snd
  have hLift (R : ProbabilityMeasure Y) :
      MeasurePreserving F (R : Measure Y) (observationLaw (R : Measure Y) hF : Measure (Y × K)) :=
    ⟨hF, rfl⟩
  have hBase : 0 < (B : Measure (Y × K)).real D := by
    change 0 < ((Q : Measure Y).map F).real D
    rw [map_measureReal_apply hF hD.1.measurableSet]
    exact hPos
  have hCond := tendsto_conditionedIdentityLaw_of_isClopen A B hWeak hD hBase
  have hTransfer (R : ProbabilityMeasure Y) :
      conditionedObservationLaw (observationLaw (R : Measure Y) hF : Measure (Y × K)) measurable_id D =
        conditionedObservationLaw (R : Measure Y) hF (U ⁻¹' E) :=
    (conditionedObservationLaw_comp_of_measurePreserving (hLift R) measurable_id hD.1.measurableSet).symm
  change Tendsto (fun n ↦ conditionedObservationLaw (observationLaw (P n : Measure Y) hF : Measure (Y × K))
    measurable_id D) atTop
    (𝓝 (conditionedObservationLaw (observationLaw (Q : Measure Y) hF : Measure (Y × K))
      measurable_id D)) at hCond
  simpa only [hTransfer] using hCond

end NHBandPoisson
