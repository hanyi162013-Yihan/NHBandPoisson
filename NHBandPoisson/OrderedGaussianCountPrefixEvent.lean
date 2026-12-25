module

public import NHBandPoisson.OrderedGaussianMarkDensity
public import NHBandPoisson.OrderedProfilePrefixConditioning

/-! Positive probability and boundary nullity of the limiting count and
mark event can be checked using the count law and ordinary Lebesgue measure. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] {m r : ℕ}

set_option maxHeartbeats 1700000 in
theorem orderedRankGaussianMarkedLaw_countPrefixEvent_eq_zero_iff
    (Q : ProbabilityMeasure (OrderedProfileCountObservation m × (ℕ → GaussianCovarianceCone I)))
    (hK : ∀ᵐ a ∂(Q : Measure (OrderedProfileCountObservation m × (ℕ → GaussianCovarianceCone I))),
      ∀ q, (a.2 q).val.PosDef)
    (S : (Fin m → ℕ) → Set (Fin r → EuclideanSpace ℝ I)) (hS : ∀ a, MeasurableSet (S a)) :
    (orderedRankGaussianMarkedLaw Q : Measure (OrderedProfileCountObservation m × (ℕ → EuclideanSpace ℝ I)))
      (orderedProfileCountPrefixEvent S) = 0 ↔
    ∀ a : Fin m → ℕ, ((Q.map Prod.fst : ProbabilityMeasure (OrderedProfileCountObservation m)) :
      Measure (OrderedProfileCountObservation m)) {x | x.2 = a} = 0 ∨ volume (S a) = 0 := by
  let X := OrderedProfileCountObservation m
  let V := EuclideanSpace ℝ I
  let A (a : Fin m → ℕ) : Set X := {x | x.2 = a}
  let D : Set (X × (Fin r → V)) := ⋃ a, A a ×ˢ S a
  let M := orderedRankGaussianMarkedLaw Q
  let P := (Q.map Prod.fst : ProbabilityMeasure X)
  have hA a : MeasurableSet (A a) := measurable_snd (measurableSet_singleton a)
  have hD : MeasurableSet D := MeasurableSet.iUnion fun a ↦ (hA a).prod (hS a)
  have hR : Measurable (readOrderedPrefix (X := X) (Y := V) r) := (continuous_readOrderedPrefix r).measurable
  have hEvent : orderedProfileCountPrefixEvent S = readOrderedPrefix r ⁻¹' D := by
    ext x
    simp [orderedProfileCountPrefixEvent, D, A, readOrderedPrefix]
  rw [hEvent, ← Measure.map_apply hR hD]
  have hEquiv := orderedRankGaussianMarkedLaw_prefix_equivalent_prod_volume Q r hK
  have hZero : ((M : Measure (X × (ℕ → V))).map (readOrderedPrefix r)) D = 0 ↔
      ((P : Measure X).prod (volume : Measure (Fin r → V))) D = 0 :=
    ⟨fun h ↦ hEquiv.2 h, fun h ↦ hEquiv.1 h⟩
  rw [hZero, measure_iUnion_null_iff]
  simp only [Measure.prod_prod, mul_eq_zero, A, P]
  rfl


theorem ae_orderedRankGaussianMarkedLaw_notMem_countPrefixFrontier
    (Q : ProbabilityMeasure (OrderedProfileCountObservation m × (ℕ → GaussianCovarianceCone I)))
    (hK : ∀ᵐ a ∂(Q : Measure (OrderedProfileCountObservation m × (ℕ → GaussianCovarianceCone I))),
      ∀ q, (a.2 q).val.PosDef)
    (S : (Fin m → ℕ) → Set (Fin r → EuclideanSpace ℝ I)) (hS : ∀ a, volume (frontier (S a)) = 0) :
    ∀ᵐ x ∂(orderedRankGaussianMarkedLaw Q : Measure (OrderedProfileCountObservation m × (ℕ → EuclideanSpace ℝ I))),
      (fun j : Fin r ↦ x.2 j.val) ∉ frontier (S x.1.2) :=
  measure_eq_zero_iff_ae_notMem.mp
    ((orderedRankGaussianMarkedLaw_countPrefixEvent_eq_zero_iff Q hK (fun a ↦ frontier (S a))
      (fun _ ↦ isClosed_frontier.measurableSet)).mpr (fun a ↦ Or.inr (hS a)))

end NHBandPoisson
