module

public import NHBandPoisson.OrderedProfileCountMarkedProcess
public import NHBandPoisson.BoundaryMembershipStability

/-! The marked process can be conditioned on a finite prefix event
whose section at each count vector has negligible boundary in the limit. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] {m r : ℕ}

def orderedProfileCountPrefixEvent (S : (Fin m → ℕ) → Set (Fin r → Y)) :
    Set (OrderedProfileCountObservation m × (ℕ → Y)) :=
  {x | (fun j : Fin r ↦ x.2 j.val) ∈ S x.1.2}

omit [TopologicalSpace Y] [BorelSpace Y] in
theorem measurableSet_orderedProfileCountPrefixEvent (S : (Fin m → ℕ) → Set (Fin r → Y))
    (hS : ∀ a, MeasurableSet (S a)) : MeasurableSet (orderedProfileCountPrefixEvent S) := by
  let D (a : Fin m → ℕ) : Set (OrderedProfileCountObservation m × (ℕ → Y)) :=
    {x | x.1.2 = a} ∩ {x | (fun j : Fin r ↦ x.2 j.val) ∈ S a}
  have hR : Measurable (fun x : OrderedProfileCountObservation m × (ℕ → Y) ↦ fun j : Fin r ↦ x.2 j.val) :=
    Measurable.of_eval fun j ↦ (measurable_pi_apply j.val).comp measurable_snd
  have hD (a : Fin m → ℕ) : MeasurableSet (D a) :=
    ((measurable_snd.comp measurable_fst) (measurableSet_singleton a)).inter
      (hR (hS a))
  convert MeasurableSet.iUnion hD using 1
  ext x
  simp [orderedProfileCountPrefixEvent, D]

set_option maxHeartbeats 1800000 in
theorem tendsto_periodicCountPrefixConditionedOrderedProfileMarkPointProcessLaw
    [PseudoMetrizableSpace Y] [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {B : Fin m → Set ℂ} (hB : ∀ j, MeasurableSet (B j))
    {T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → Y} (hT : ∀ n, Measurable (T n))
    {Q : ProbabilityMeasure (OrderedProfileCountObservation m × (ℕ → Y))}
    (hQ : Q.map Prod.fst = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB))
    (hWeak : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      ((measurable_periodicOrderedProfileCountObservation (s n) (z n) hB).prodMk (hT n))) atTop (𝓝 Q))
    (S : (Fin m → ℕ) → Set (Fin r → Y)) (hS : ∀ a, MeasurableSet (S a))
    (hBoundary : ∀ᵐ y ∂(Q : Measure (OrderedProfileCountObservation m × (ℕ → Y))),
      (fun j : Fin r ↦ y.2 j.val) ∉ frontier (S y.1.2))
    (hPos : 0 < (Q : Measure (OrderedProfileCountObservation m × (ℕ → Y))).real
      (orderedProfileCountPrefixEvent S)) :
    Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n))
      ((fun x ↦ (periodicOrderedProfileCountObservation (s n) (z n) B x, T n x)) ⁻¹'
        orderedProfileCountPrefixEvent S))
      atTop (𝓝 (conditionedObservationLaw (Q : Measure (OrderedProfileCountObservation m × (ℕ → Y)))
        ((measurable_orderedProfileMarkPointProcess left).comp continuous_forgetOrderedProfileCounts.measurable)
        (orderedProfileCountPrefixEvent S))) := by
  have hD := measurableSet_orderedProfileCountPrefixEvent S hS
  apply tendsto_periodicConditionedOrderedProfileMarkPointProcessLaw_of_event W L hN left s z hB hT hQ hWeak
    _ (fun n ↦ ((measurable_periodicOrderedProfileCountObservation (s n) (z n) hB).prodMk (hT n)) hD)
    _ hD hPos
  filter_upwards [hBoundary] with y hy x hx
  have hCount := hx.fst_nhds.snd_nhds.eventually
    ((isOpen_discrete ({y.1.2} : Set (Fin m → ℕ))).mem_nhds (mem_singleton _))
  have hR : Continuous (fun y : OrderedProfileCountObservation m × (ℕ → Y) ↦ fun j : Fin r ↦ y.2 j.val) :=
    continuous_snd.comp (continuous_readOrderedPrefix r)
  have hMarks := eventually_mem_iff_of_tendsto_of_notMem_frontier (hR.continuousAt.tendsto.comp hx) hy
  filter_upwards [hCount, hMarks] with n hn hm
  change (fun j : Fin r ↦ T n (x n) j.val) ∈ S (periodicOrderedProfileCountObservation (s n) (z n) B (x n)).2 ↔
    (fun j : Fin r ↦ y.2 j.val) ∈ S y.1.2
  rw [show (periodicOrderedProfileCountObservation (s n) (z n) B (x n)).2 = y.1.2 from hn]
  exact hm

end NHBandPoisson
