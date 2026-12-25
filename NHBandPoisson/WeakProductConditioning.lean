module

public import NHBandPoisson.WeakConditioningNullFrontier

/-! Conditioning on a positive continuity event of the second factor
preserves the first marginal of a limiting product law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology

namespace NHBandPoisson

theorem tendsto_conditionedObservationLaw_fst_of_prod_limit {X Y : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : ℕ → ProbabilityMeasure (X × Y)) (A : ProbabilityMeasure X) (B : ProbabilityMeasure Y)
    (hP : Tendsto P atTop (𝓝 (A.prod B))) {E : Set Y} (hE : MeasurableSet E)
    (hNull : (B : Measure Y) (frontier E) = 0) (hPos : 0 < (B : Measure Y).real E) :
    Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure (X × Y)) measurable_fst (univ ×ˢ E))
      atTop (𝓝 A) := by
  let D := (univ : Set X) ×ˢ E
  have hD : MeasurableSet D := MeasurableSet.univ.prod hE
  have hMass : (A.prod B : Measure (X × Y)) D = (B : Measure Y) E := by
    change ((A : Measure X).prod (B : Measure Y)) (univ ×ˢ E) = _
    rw [Measure.prod_prod, measure_univ, one_mul]
  have hNonzero : (B : Measure Y) E ≠ 0 := fun h ↦ hPos.ne' (by simp [measureReal_def, h])
  have hFrontier : (A.prod B : Measure (X × Y)) (frontier D) = 0 := by
    change ((A : Measure X).prod (B : Measure Y)) (frontier (univ ×ˢ E)) = 0
    rw [frontier_univ_prod_eq, Measure.prod_prod, hNull, mul_zero]
  have hPos' : 0 < (A.prod B : Measure (X × Y)).real D := by
    rwa [measureReal_def, hMass, ← measureReal_def]
  have hLimit : conditionedObservationLaw (A.prod B : Measure (X × Y)) measurable_fst D = A := by
    have hSwap : MeasurePreserving (Prod.swap : X × Y → Y × X)
        (A.prod B : Measure (X × Y)) (B.prod A : Measure (Y × X)) :=
      ⟨measurable_swap, Measure.prod_swap⟩
    have hPre : (Prod.swap : X × Y → Y × X) ⁻¹' (E ×ˢ (univ : Set X)) = D := by
      ext p
      simp [D]
    simpa only [hPre, Function.comp_def, Prod.snd_swap,
      conditionedObservationLaw_prod_snd_of_ne_zero B A hE hNonzero] using
      (conditionedObservationLaw_comp_of_measurePreserving hSwap measurable_snd (hE.prod MeasurableSet.univ))
  have h := tendsto_conditionedObservationLaw_of_weak_of_null_frontier P (A.prod B) hP
    hD hFrontier hPos' continuous_fst
  rw [hLimit] at h
  exact h

end NHBandPoisson
