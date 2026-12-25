module

public import NHBandPoisson.OrderedMarkedRectangleCountLimit
public import NHBandPoisson.DiscreteObservationConditioning
public import NHBandPoisson.PeriodicEntropyPowerPointProcess
public import NHBandPoisson.OrderedEntropyPowerCovarianceFloor
public import NHBandPoisson.OrderedGaussianMarkDensity

/-! A single covariance subsequence works for any finite collection of
mark continuity sets paired with the prescribed bounded Borel spectral windows. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace

open NHBandPoisson.LocallyFiniteBorelObservation
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicEntropyPowerRectangleCountSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
    ∀ (B : ℕ → Set ℂ) (hB : ∀ j, MeasurableSet (B j)), (∀ j, Bornology.IsBounded (B j)) →
    ∀ {I : Type*} [Fintype I] [DecidableEq I], ∀ p : I → ℕ, Injective p → (∀ i, 2 ≤ p i) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
      ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedProfileWindowObservation × (ℕ → GaussianCovarianceCone (Option I)))),
        StrictMono t ∧
        Q.map Prod.fst = observationLaw MarkedPoissonSample.law
          ((measurable_orderedProfileWindowObservation left hB).comp measurable_poissonOrderedSampledAnchorProfiles) ∧
        Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
          (((measurable_orderedProfileWindowObservation left hB).comp
            (measurable_orderedFullSampledAnchorProfiles (s (t n)) (z (t n)))).prodMk
            (measurable_periodicOrderedEntropyPowerCovariances p (fun _ ↦ left) (s (t n)) (z (t n)))))
          atTop (𝓝 Q) ∧
            ∀ (m : ℕ) (b : Fin m → ℕ) (U : Fin m → Set (EuclideanSpace ℝ (Option I)))
          (hU : ∀ i, MeasurableSet (U i)), (∀ i, volume (frontier (U i)) = 0) →
          let μ n := fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n))
          let ν : Measure (OrderedProfileWindowObservation × (ℕ → EuclideanSpace ℝ (Option I))) :=
            orderedRankGaussianMarkedLaw Q
          let F n := periodicEntropyPowerPointProcess p left (s (t n)) (z (t n))
          let G := orderedProfileMarkPointProcess left ∘ forgetOrderedWindowMembership
          let hF n := measurable_periodicEntropyPowerPointProcess p left (s (t n)) (z (t n))
          let hG := (measurable_orderedProfileMarkPointProcess left).comp continuous_forgetOrderedWindowMembership.measurable
          let R := markedRectangleCountVector B b U
          let hR := measurable_markedRectangleCountVector hB b hU
          Tendsto (fun n ↦ observationLaw (μ n) ((hF n).prodMk (hR.comp (hF n))))
              atTop (𝓝 (observationLaw ν (hG.prodMk (hR.comp hG)))) ∧
          TendstoUniformly (fun n C ↦ ((μ n).map (R ∘ F n)).real C)
            (fun C ↦ (ν.map (R ∘ G)).real C) atTop ∧
          ∀ C : Set (Fin m → ℕ), 0 < ν.real ((R ∘ G) ⁻¹' C) →
            Tendsto (fun n ↦ conditionedObservationLaw (μ n) (hF n) ((R ∘ F n) ⁻¹' C))
              atTop (𝓝 (conditionedObservationLaw ν hG ((R ∘ G) ⁻¹' C)))

set_option maxHeartbeats 3600000 in
theorem bulkPeriodicEntropyPowerRectangleCountSubsequenceLaw_of_borelCoupling
    (hRadial : BulkPeriodicSampledRadialFamilyMarkLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    (hBorel : BulkPeriodicSampledAnchorProfileBorelCoupling) :
    BulkPeriodicEntropyPowerRectangleCountSubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left B hB hBb I _ _ p hp hOrder _ _ s
  letI : CompleteSpace CircleBlockProfileMark :=
    completeSpace_iff_isComplete_univ.mpr (isCompact_univ : IsCompact (univ : Set CircleBlockProfileMark)).isComplete
  letI : MetricSpace Bool := metrizableSpaceMetric Bool
  letI : CompleteSpace Bool := completeSpace_iff_isComplete_univ.mpr (isCompact_univ : IsCompact (univ : Set Bool)).isComplete
  letI := upgradeIsCompletelyMetrizable OrderedProfileWindowObservation
  let H n := orderedProfileWindowObservation left B ∘ orderedFullSampledAnchorProfiles (W := W n + 1) (L := L n) (s n) (z n)
  have hH n : Measurable (H n) := (measurable_orderedProfileWindowObservation left hB).comp
    (measurable_orderedFullSampledAnchorProfiles (s n) (z n))
  have hHI n U x : H n (unitaryFamilyAnchorInput U x) = H n x := by
    apply congrArg (orderedProfileWindowObservation left B)
    funext q left'
    exact fullSampledRankObservation_unitary left' (s n) (z n) (rankIndexWithFallback _ q) U x
  have hWeak := tendsto_periodicOrderedProfileWindowObservationLaw hBorel hδ hδ' (fun n ↦ W n + 1) L
    (fun n ↦ Nat.succ_pos _) hL hN hScale z hz left hB hBb
  have hp₀ i : p i ≠ 0 := by have := hOrder i; omega
  obtain ⟨t, Q, ht, hQ, _, hCov, hLaw⟩ := exists_periodicOrderedEntropyPowerLaw_subsequence
    hRadial hCoupling hLower hδ hδ' W L hL hW hN hScale z hz p hp₀ (fun _ ↦ left) hH hHI hWeak
  refine ⟨t, Q, ht, hQ, hCov, ?_⟩
  let W' n := W (t n)
  let L' n := L (t n)
  letI : ∀ n, NeZero (L' n) := fun n ↦ inferInstanceAs (NeZero (L (t n)))
  letI : ∀ n, NeZero (Fintype.card (Site (W' n + 1) (L' n))) := fun n ↦
    inferInstanceAs (NeZero (Fintype.card (Site (W (t n) + 1) (L (t n)))))
  let T n (x : FullAnchorInput (W' n + 1) (L' n)) :=
    (periodicOrderedEntropyPowerObservation (H (t n)) p (fun _ ↦ left) (s (t n)) (z (t n)) x).2
  have hT n : Measurable (T n) := measurable_snd.comp
    (measurable_periodicOrderedEntropyPowerObservation (hH (t n)) p (fun _ ↦ left) (s (t n)) (z (t n)))
  obtain ⟨c, hc, hFloor⟩ := exists_ae_uniformFloor_of_periodicOrderedEntropyPowerCovarianceLimit
    p hp hOrder W' L' (fun n ↦ hL (t n)) (fun _ ↦ left) (s ∘ t) (z ∘ t) (fun n ↦ hH (t n)) hCov
  have hK := hFloor.mono fun _ h q ↦ posDef_of_mem_covarianceWithFloor hc (h q)
  have hGeomLaw := (map_orderedRankGaussianMarkedLaw_fst Q).trans hQ
  intro m b U hU hFront
  have hNoBoundary := ae_all_iff.mpr fun q ↦ ae_all_iff.mpr fun i ↦
    ae_orderedRankGaussianMarkedLaw_rank_notMem_of_volume_eq_zero Q q (hK.mono fun _ h ↦ h q)
      (isClosed_frontier (s := U i)).measurableSet (hFront i)
  have hJoint := tendsto_periodicOrderedMarkedRectangleCountLaw (fun n ↦ W' n + 1) L' (hN.comp ht.tendsto_atTop)
    left (s ∘ t) (z ∘ t) hB hBb b hU hT hGeomLaw hLaw hNoBoundary
  intro μ ν F G hF hG R hR
  refine ⟨hJoint, ?_, ?_⟩
  · let P n := observationLaw (μ n) ((hF n).prodMk (hR.comp (hF n)))
    let P₀ := observationLaw ν (hG.prodMk (hR.comp hG))
    have hMap : Continuous (fun Q : ProbabilityMeasure (AnchorDirectionPointProcess (EuclideanSpace ℝ (Option I)) × (Fin m → ℕ)) ↦
        Q.map Prod.snd) := ProbabilityMeasure.continuous_map continuous_snd
    have hCount : Tendsto (fun n ↦ (P n).map Prod.snd) atTop (𝓝 (P₀.map Prod.snd)) :=
      hMap.continuousAt.tendsto.comp hJoint
    have hCountN n : ((P n).map Prod.snd : Measure (Fin m → ℕ)) = (μ n).map (R ∘ F n) :=
      Measure.map_map measurable_snd ((hF n).prodMk (hR.comp (hF n)))
    have hCount₀ : (P₀.map Prod.snd : Measure (Fin m → ℕ)) = ν.map (R ∘ G) :=
      Measure.map_map measurable_snd (hG.prodMk (hR.comp hG))
    simpa only [hCountN, hCount₀] using tendstoUniformly_measureReal_of_weak_discrete _ _ hCount
  · exact tendsto_conditionedObservationLaw_of_joint_discrete ν μ hG hF (hR.comp hG)
      (fun n ↦ hR.comp (hF n)) hJoint

end NHBandPoisson
