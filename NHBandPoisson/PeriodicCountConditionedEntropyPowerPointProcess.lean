module

public import NHBandPoisson.PeriodicEntropyPowerPointProcess
public import NHBandPoisson.OrderedProfileCountMarkedProcess

/-! The same covariance-convergent subsequence gives the vague
entropy–power marking law after any positive-probability count event. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicCountConditionedEntropyPowerPointProcessSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
    ∀ (m : ℕ) (B : Fin m → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
    ∀ {I : Type*} [Fintype I] [DecidableEq I], ∀ p : I → ℕ, (∀ i, p i ≠ 0) →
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
        ∀ C : Set (Fin m → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
          Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
            (measurable_periodicEntropyPowerPointProcess p left (s (t n)) (z (t n)))
            (sampledAnchorProfileCountVectorEvent (s (t n)) (z (t n)) B C))
            atTop (𝓝 (conditionedObservationLaw
              (orderedRankGaussianMarkedLaw Q : Measure (OrderedProfileCountObservation m × (ℕ → EuclideanSpace ℝ (Option I))))
              ((measurable_orderedProfileMarkPointProcess left).comp continuous_forgetOrderedProfileCounts.measurable)
              (orderedProfileCountMarkEvent C)))

set_option maxHeartbeats 2300000 in
theorem exists_periodicOrderedEntropyPowerCountLaw_subsequence
    (hRadial : BulkPeriodicSampledRadialFamilyMarkLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    (hBorel : BulkPeriodicSampledAnchorProfileBorelCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n + 1) (L n)))]
    (hL : ∀ n, 4 ≤ L n) (hW : Tendsto W atTop atTop)
    (hN : Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (left : Bool)
    {m : ℕ} {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    {I : Type*} [Fintype I] [DecidableEq I] (p : I → ℕ) (hp : ∀ i, p i ≠ 0) :
    let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
    ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedProfileCountObservation m × (ℕ → GaussianCovarianceCone (Option I)))),
      StrictMono t ∧
      Q.map Prod.fst = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        ((measurable_periodicOrderedProfileCountObservation (s (t n)) (z (t n)) hB).prodMk
          (measurable_periodicOrderedEntropyPowerCovariances p (fun _ ↦ left) (s (t n)) (z (t n))))) atTop (𝓝 Q) ∧
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
        (measurable_periodicOrderedEntropyPowerObservation
          (measurable_periodicOrderedProfileCountObservation (s (t n)) (z (t n)) hB) p (fun _ ↦ left) (s (t n)) (z (t n))))
        atTop (𝓝 (orderedRankGaussianMarkedLaw Q)) := by
  intro s
  letI : CompleteSpace CircleBlockProfileMark :=
    completeSpace_iff_isComplete_univ.mpr (isCompact_univ : IsCompact (univ : Set CircleBlockProfileMark)).isComplete
  letI := upgradeIsCompletelyMetrizable (OrderedProfileCountObservation m)
  let H n := periodicOrderedProfileCountObservation (W := W n + 1) (L := L n) (s n) (z n) B
  have hH n : Measurable (H n) := measurable_periodicOrderedProfileCountObservation (s n) (z n) hB
  have hHI n U x : H n (unitaryFamilyAnchorInput U x) = H n x :=
    periodicOrderedProfileCountObservation_unitary (s n) (z n) B U x
  have hWeak : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n)) (hH n)) atTop
      (𝓝 (observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB))) :=
    tendsto_periodicOrderedProfileCountObservationLaw hBorel hδ hδ' (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _)
      hL hN hScale z hz hB hBb
  obtain ⟨t, Q, ht, hQ, _, hCov, hLaw⟩ := exists_periodicOrderedEntropyPowerLaw_subsequence
    hRadial hCoupling hLower hδ hδ' W L hL hW hN hScale z hz p hp (fun _ ↦ left) hH hHI hWeak
  exact ⟨t, Q, ht, hQ, hCov, hLaw⟩

set_option maxHeartbeats 2300000 in
theorem bulkPeriodicCountConditionedEntropyPowerPointProcessSubsequenceLaw_of_borelCoupling
    (hRadial : BulkPeriodicSampledRadialFamilyMarkLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    (hBorel : BulkPeriodicSampledAnchorProfileBorelCoupling) :
    BulkPeriodicCountConditionedEntropyPowerPointProcessSubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left m B hB hBb I _ _ p hp _ _ s
  obtain ⟨t, Q, ht, hQ, hCov, hLaw⟩ := exists_periodicOrderedEntropyPowerCountLaw_subsequence
    hRadial hCoupling hLower hBorel hδ hδ' W L hL hW hN hScale z hz left hB hBb p hp
  refine ⟨t, Q, ht, hQ, hCov, ?_⟩
  intro C hPos
  let W' n := W (t n) + 1
  let L' n := L (t n)
  letI : ∀ n, NeZero (L' n) := fun n ↦ inferInstanceAs (NeZero (L (t n)))
  letI : ∀ n, NeZero (Fintype.card (Site (W' n) (L' n))) := fun n ↦
    inferInstanceAs (NeZero (Fintype.card (Site (W (t n) + 1) (L (t n)))))
  let T n (x : FullAnchorInput (W' n) (L' n)) (q : ℕ) :=
    markedSiteEntropyPowerVector p (W (t n)) (periodicOrderedEigenpair (fun _ ↦ left) (s (t n)) (z (t n)) x q).2
  have hT n : Measurable (T n) := measurable_snd.comp
    (measurable_periodicOrderedEntropyPowerObservation (measurable_periodicOrderedProfileCountObservation (s (t n)) (z (t n)) hB) p (fun _ ↦ left) (s (t n)) (z (t n)))
  have hGeomLaw : (orderedRankGaussianMarkedLaw Q).map Prod.fst =
      observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB) :=
    (map_orderedRankGaussianMarkedLaw_fst Q).trans hQ
  exact tendsto_periodicCountConditionedOrderedProfileMarkPointProcessLaw W' L' (hN.comp ht.tendsto_atTop)
    left (s ∘ t) (z ∘ t) hB C hPos hT hGeomLaw hLaw

end NHBandPoisson
