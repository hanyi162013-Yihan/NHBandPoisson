module

public import NHBandPoisson.PeriodicOrderedEntropyPowerSubsequence
public import NHBandPoisson.OrderedProfileMarkPointProcess
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-! On subsequences the periodic Poisson points retain jointly Gaussian
entropy and power marks with their profile-dependent covariance. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology Matrix.Norms.L2Operator

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

def periodicEntropyPowerPointProcess {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]
    (p : I → ℕ) (left : Bool) (s : ℝ) (z : ℂ) :
    FullAnchorInput (W + 1) L → AnchorDirectionPointProcess (EuclideanSpace ℝ (Option I)) :=
  finitePeriodicOrderedMarkPointProcess left s z
    (fun x q ↦ markedSiteEntropyPowerVector p W (periodicOrderedEigenpair (fun _ ↦ left) s z x q).2)

theorem measurable_periodicEntropyPowerPointProcess {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]
    (p : I → ℕ) (left : Bool) (s : ℝ) (z : ℂ) :
    Measurable (periodicEntropyPowerPointProcess (W := W) (L := L) p left s z) := by
  apply measurable_finitePeriodicOrderedMarkPointProcess
  exact Measurable.of_eval fun q ↦ (measurable_markedSiteEntropyPowerVector p W).comp
    (measurable_snd.comp (measurable_periodicOrderedEigenpair (fun _ ↦ left) s z q))

def BulkPeriodicEntropyPowerPointProcessSubsequenceLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : Bool,
    ∀ {I : Type*} [Fintype I] [DecidableEq I], ∀ p : I → ℕ, (∀ i, p i ≠ 0) →
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
      ∃ (t : ℕ → ℕ) (Q : ProbabilityMeasure (OrderedSampledAnchorProfiles × (ℕ → GaussianCovarianceCone (Option I)))),
        StrictMono t ∧
        Q.map Prod.fst = observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles ∧
        (∀ᵐ x ∂(Q : Measure (OrderedSampledAnchorProfiles × (ℕ → GaussianCovarianceCone (Option I)))), ∀ j,
          x.2 j ∈ gaussianCovarianceEntryBox (sphericalEntropyPowerCovariance p)) ∧
        Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
          ((measurable_orderedFullSampledAnchorProfiles (s (t n)) (z (t n))).prodMk
            (measurable_periodicOrderedEntropyPowerCovariances p (fun _ ↦ left) (s (t n)) (z (t n)))))
          atTop (𝓝 Q) ∧
        Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W (t n) + 1) (L (t n)))
          (measurable_periodicEntropyPowerPointProcess p left (s (t n)) (z (t n)))) atTop
          (𝓝 ((orderedRankGaussianMarkedLaw Q).map (orderedProfileMarkPointProcess left)))

set_option maxHeartbeats 2300000 in
theorem bulkPeriodicEntropyPowerPointProcessSubsequenceLaw_of_orderedProfiles
    (hRadial : BulkPeriodicSampledRadialFamilyMarkLaw)
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c > 0,
      ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z)
    (hGeom : BulkPeriodicOrderedSampledAnchorProfileLaw) :
    BulkPeriodicEntropyPowerPointProcessSubsequenceLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left I _ _ p hp _ _ s
  letI : CompleteSpace CircleBlockProfileMark :=
    completeSpace_iff_isComplete_univ.mpr (isCompact_univ : IsCompact (univ : Set CircleBlockProfileMark)).isComplete
  letI := upgradeIsCompletelyMetrizable OrderedSampledAnchorProfiles
  let H n := orderedFullSampledAnchorProfiles (W := W n + 1) (L := L n) (s n) (z n)
  have hH n : Measurable (H n) := measurable_orderedFullSampledAnchorProfiles (s n) (z n)
  have hHI n U x : H n (unitaryFamilyAnchorInput U x) = H n x := by
    funext q left'
    exact fullSampledRankObservation_unitary left' (s n) (z n) (rankIndexWithFallback _ q) U x
  have hWeak : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n)) (hH n)) atTop
      (𝓝 (observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles)) :=
    hGeom δ hδ hδ' (fun n ↦ W n + 1) L (fun n ↦ Nat.succ_pos _) hL hN hScale z hz
  obtain ⟨t, Q, ht, hQ, hBox, hCov, hLaw⟩ := exists_periodicOrderedEntropyPowerLaw_subsequence
    hRadial hCoupling hLower hδ hδ' W L hL hW hN hScale z hz p hp (fun _ ↦ left) hH hHI hWeak
  refine ⟨t, Q, ht, hQ, hBox, hCov, ?_⟩
  let W' n := W (t n) + 1
  let L' n := L (t n)
  letI : ∀ n, NeZero (L' n) := fun n ↦ inferInstanceAs (NeZero (L (t n)))
  letI : ∀ n, NeZero (Fintype.card (Site (W' n) (L' n))) := fun n ↦
    inferInstanceAs (NeZero (Fintype.card (Site (W (t n) + 1) (L (t n)))))
  let T n (x : FullAnchorInput (W' n) (L' n)) (q : ℕ) :=
    markedSiteEntropyPowerVector p (W (t n)) (periodicOrderedEigenpair (fun _ ↦ left) (s (t n)) (z (t n)) x q).2
  have hT n : Measurable (T n) := measurable_snd.comp
    (measurable_periodicOrderedEntropyPowerObservation (hH (t n)) p (fun _ ↦ left) (s (t n)) (z (t n)))
  have hGeomLaw : (orderedRankGaussianMarkedLaw Q).map Prod.fst =
      observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles :=
    (map_orderedRankGaussianMarkedLaw_fst Q).trans hQ
  exact tendsto_periodicOrderedProfileMarkPointProcessLaw W' L' (hN.comp ht.tendsto_atTop)
    left (s ∘ t) (z ∘ t) hT hGeomLaw hLaw

end NHBandPoisson
