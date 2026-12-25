module

public import NHBandPoisson.PeriodicCountConditionedEntropyPowerPointProcess
public import NHBandPoisson.OrderedEntropyPowerCovarianceFloor
public import NHBandPoisson.OrderedGaussianCountPrefixEvent

/-! The same subsequence works for arbitrary finite-prefix selection
by count-dependent Borel sets with Lebesgue-null boundaries. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicPrefixConditionedEntropyPowerPointProcessSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
    ∀ (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ j, MeasurableSet (B j)), (∀ j, Bornology.IsBounded (B j)) →
    ∀ {I : Type*} [Fintype I] [DecidableEq I], ∀ p : I → ℕ, Injective p → (∀ i, 2 ≤ p i) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
      ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedProfileCountObservation m × (ℕ → GaussianCovarianceCone (Option I)))),
        StrictMono t ∧
        Q.map Prod.fst = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB) ∧
        Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
          ((measurable_periodicOrderedProfileCountObservation (s (t n)) (z (t n)) hB).prodMk
            (measurable_periodicOrderedEntropyPowerCovariances p (fun _ ↦ left) (s (t n)) (z (t n)))))
          atTop (𝓝 Q) ∧
        ∀ (r : ℕ) (S : (Fin m → ℕ) → Set (Fin r → EuclideanSpace ℝ (Option I))),
          (∀ a, MeasurableSet (S a)) → (∀ a, volume (frontier (S a)) = 0) →
          (∃ a, 0 < MarkedPoissonSample.law (poissonSpectralCountVectorEvent B {a}) ∧ 0 < volume (S a)) →
          Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
            (measurable_periodicEntropyPowerPointProcess p left (s (t n)) (z (t n)))
            (periodicOrderedEntropyPowerObservation (periodicOrderedProfileCountObservation (s (t n)) (z (t n)) B)
              p (fun _ ↦ left) (s (t n)) (z (t n)) ⁻¹' orderedProfileCountPrefixEvent S))
          atTop (𝓝 (conditionedObservationLaw
            (orderedRankGaussianMarkedLaw Q : Measure (OrderedProfileCountObservation m × (ℕ → EuclideanSpace ℝ (Option I))))
            ((measurable_orderedProfileMarkPointProcess left).comp continuous_forgetOrderedProfileCounts.measurable)
            (orderedProfileCountPrefixEvent S)))

set_option maxHeartbeats 2700000 in
theorem bulkPeriodicPrefixConditionedEntropyPowerPointProcessSubsequenceLaw_of_borelCoupling
    (hRadial : BulkPeriodicSampledRadialFamilyMarkLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    (hBorel : BulkPeriodicSampledAnchorProfileBorelCoupling) :
    BulkPeriodicPrefixConditionedEntropyPowerPointProcessSubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left m B hB hBb I _ _ p hp hOrder _ _ s
  have hp₀ i : p i ≠ 0 := by have := hOrder i; omega
  obtain ⟨t, Q, ht, hQ, hCov, hLaw⟩ := exists_periodicOrderedEntropyPowerCountLaw_subsequence
    hRadial hCoupling hLower hBorel hδ hδ' W L hL hW hN hScale z hz left hB hBb p hp₀
  refine ⟨t, Q, ht, hQ, hCov, ?_⟩
  let W' n := W (t n)
  let L' n := L (t n)
  letI : ∀ n, NeZero (L' n) := fun n ↦ inferInstanceAs (NeZero (L (t n)))
  letI : ∀ n, NeZero (Fintype.card (Site (W' n + 1) (L' n))) := fun n ↦
    inferInstanceAs (NeZero (Fintype.card (Site (W (t n) + 1) (L (t n)))))
  let H n := periodicOrderedProfileCountObservation (W := W' n + 1) (L := L' n) (s (t n)) (z (t n)) B
  have hH n : Measurable (H n) := measurable_periodicOrderedProfileCountObservation (s (t n)) (z (t n)) hB
  let T n (x : FullAnchorInput (W' n + 1) (L' n)) :=
    (periodicOrderedEntropyPowerObservation (H n) p (fun _ ↦ left) (s (t n)) (z (t n)) x).2
  have hT n : Measurable (T n) := measurable_snd.comp
    (measurable_periodicOrderedEntropyPowerObservation (hH n) p (fun _ ↦ left) (s (t n)) (z (t n)))
  letI := upgradeIsCompletelyMetrizable (OrderedProfileCountObservation m)
  obtain ⟨c, hc, hFloor⟩ := exists_ae_uniformFloor_of_periodicOrderedEntropyPowerCovarianceLimit
    p hp hOrder W' L' (fun n ↦ hL (t n)) (fun _ ↦ left) (s ∘ t) (z ∘ t) hH hCov
  have hGeomLaw : (orderedRankGaussianMarkedLaw Q).map Prod.fst =
      observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB) :=
    (map_orderedRankGaussianMarkedLaw_fst Q).trans hQ
  have hK := hFloor.mono fun _ h q ↦ posDef_of_mem_covarianceWithFloor hc (h q)
  intro r S hS hBoundary hPos
  obtain ⟨a, ha, hv⟩ := hPos
  let M := (orderedRankGaussianMarkedLaw Q : Measure (OrderedProfileCountObservation m × (ℕ → EuclideanSpace ℝ (Option I))))
  have hQPos : 0 < ((Q.map Prod.fst : ProbabilityMeasure (OrderedProfileCountObservation m)) :
      Measure (OrderedProfileCountObservation m)) {x | x.2 = a} := by
    rw [hQ]
    change 0 < MarkedPoissonSample.law.map (poissonOrderedProfileCountObservation B) {x | x.2 = a}
    have hA : MeasurableSet {x : OrderedProfileCountObservation m | x.2 = a} :=
      measurable_snd (measurableSet_singleton a)
    rw [Measure.map_apply (measurable_poissonOrderedProfileCountObservation hB) hA]
    exact ha
  have hMPos : 0 < M.real (orderedProfileCountPrefixEvent S) := by
    apply ENNReal.toReal_pos _ (measure_ne_top _ _)
    intro hZero
    exact ((orderedRankGaussianMarkedLaw_countPrefixEvent_eq_zero_iff Q hK S hS).mp hZero a).elim
      hQPos.ne' hv.ne'
  exact tendsto_periodicCountPrefixConditionedOrderedProfileMarkPointProcessLaw
    (fun n ↦ W' n + 1) L' (hN.comp ht.tendsto_atTop) left (s ∘ t) (z ∘ t) hB hT hGeomLaw hLaw
    S hS (ae_orderedRankGaussianMarkedLaw_notMem_countPrefixFrontier Q hK S hBoundary) hMPos

end NHBandPoisson
