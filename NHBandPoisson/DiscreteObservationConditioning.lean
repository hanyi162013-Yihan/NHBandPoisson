module

public import NHBandPoisson.PeriodicOrderedCountConditionedDirections
public import NHBandPoisson.ConditionedObservationMap
public import NHBandPoisson.DiscreteProbabilityVariation

/-! Joint weak convergence with an observed discrete variable permits
conditioning on any positive-probability event of that variable. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendstoUniformly_measureReal_of_weak_discrete {J : Type*} [Countable J]
    [TopologicalSpace J] [DiscreteTopology J] [MeasurableSpace J] [BorelSpace J] [HasOuterApproxClosed J]
    (P : ℕ → ProbabilityMeasure J) (Q : ProbabilityMeasure J) (h : Tendsto P atTop (𝓝 Q)) :
    TendstoUniformly (fun n E ↦ (P n : Measure J).real E) (fun E ↦ (Q : Measure J).real E) atTop := by
  apply tendstoUniformly_discreteProbability_of_singletons (fun n ↦ (P n : Measure J)) (Q : Measure J)
  intro a
  have hBoundary : (Q : Measure J) (frontier {a}) = 0 := by simp [isClopen_discrete ({a} : Set J)]
  exact (ENNReal.continuousAt_toReal (measure_ne_top (Q : Measure J) {a})).tendsto.comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hBoundary)

theorem tendsto_conditionedObservationLaw_of_joint_discrete
    {Ω : Type*} {Ωₙ : ℕ → Type*} [MeasurableSpace Ω] [∀ n, MeasurableSpace (Ωₙ n)]
    {X J : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace J] [DiscreteTopology J] [MeasurableSpace J] [BorelSpace J] [BorelSpace (X × J)]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (μₙ : ∀ n, Measure (Ωₙ n)) [∀ n, IsProbabilityMeasure (μₙ n)]
    {F : Ω → X} {Fₙ : ∀ n, Ωₙ n → X} (hF : Measurable F) (hFₙ : ∀ n, Measurable (Fₙ n))
    {T : Ω → J} {Tₙ : ∀ n, Ωₙ n → J} (hT : Measurable T) (hTₙ : ∀ n, Measurable (Tₙ n))
    (hWeak : Tendsto (fun n ↦ observationLaw (μₙ n) ((hFₙ n).prodMk (hTₙ n))) atTop
      (𝓝 (observationLaw μ (hF.prodMk hT))))
    (C : Set J) (hPos : 0 < μ.real (T ⁻¹' C)) :
    Tendsto (fun n ↦ conditionedObservationLaw (μₙ n) (hFₙ n) (Tₙ n ⁻¹' C)) atTop
      (𝓝 (conditionedObservationLaw μ hF (T ⁻¹' C))) := by
  let D : Set (X × J) := Prod.snd ⁻¹' C
  have hD : IsClopen D := (isClopen_discrete C).preimage continuous_snd
  let P n := observationLaw (μₙ n) ((hFₙ n).prodMk (hTₙ n))
  let Q := observationLaw μ (hF.prodMk hT)
  have hQPos : 0 < (Q : Measure (X × J)).real D := by
    change 0 < (μ.map (fun x ↦ (F x, T x))).real D
    rw [map_measureReal_apply (hF.prodMk hT) hD.1.measurableSet]
    exact hPos
  have hCond := tendsto_conditionedIdentityLaw_of_isClopen P Q hWeak hD hQPos
  have hMap : Continuous (fun A : ProbabilityMeasure (X × J) ↦ A.map Prod.fst) :=
    ProbabilityMeasure.continuous_map continuous_fst
  have hTransferN n : (conditionedObservationLaw (P n : Measure (X × J)) measurable_id D).map Prod.fst =
      conditionedObservationLaw (μₙ n) (hFₙ n) (Tₙ n ⁻¹' C) := by
    rw [map_conditionedObservationLaw _ measurable_id D measurable_fst]
    have hM : MeasurePreserving (fun x ↦ (Fₙ n x, Tₙ n x)) (μₙ n) (P n : Measure (X × J)) :=
      ⟨(hFₙ n).prodMk (hTₙ n), rfl⟩
    exact (conditionedObservationLaw_comp_of_measurePreserving hM measurable_fst hD.1.measurableSet).symm
  have hTransferQ : (conditionedObservationLaw (Q : Measure (X × J)) measurable_id D).map Prod.fst =
      conditionedObservationLaw μ hF (T ⁻¹' C) := by
    rw [map_conditionedObservationLaw _ measurable_id D measurable_fst]
    have hM : MeasurePreserving (fun x ↦ (F x, T x)) μ (Q : Measure (X × J)) := ⟨hF.prodMk hT, rfl⟩
    exact (conditionedObservationLaw_comp_of_measurePreserving hM measurable_fst hD.1.measurableSet).symm
  have h := hMap.continuousAt.tendsto.comp hCond
  change Tendsto (fun n ↦ (conditionedObservationLaw (P n : Measure (X × J)) measurable_id D).map Prod.fst) atTop
    (𝓝 ((conditionedObservationLaw (Q : Measure (X × J)) measurable_id D).map Prod.fst)) at h
  rw [hTransferQ] at h
  exact h.congr fun n ↦ hTransferN n

end NHBandPoisson
