module

public import NHBandPoisson.OrderedRankGaussianMarkedLaw
public import NHBandPoisson.PeriodicGroupedReindexedEntropyPowerSubsequence

/-! The finite prefixes of the ordered entropy and power observations
are the corresponding grouped rank readouts. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I X : Type*} [Fintype I] [DecidableEq I]
variable {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]

def periodicOrderedEigenpair (left : ℕ → Bool) (s : ℝ) (z : ℂ)
    (x : FullAnchorInput (W + 1) L) (q : ℕ) : EigenpairMark (W + 1) L :=
  indexedOrientedEigenpair (left q)
    (periodicRadialRankLineIndex (left q) s z (rankIndexWithFallback _ q) x.1) x.1

theorem measurable_periodicOrderedEigenpair (left : ℕ → Bool) (s : ℝ) (z : ℂ) (q : ℕ) :
    Measurable (fun x : FullAnchorInput (W + 1) L ↦ periodicOrderedEigenpair left s z x q) :=
  (measurable_selectedReadout
    (measurable_periodicRadialRankLineIndex (left q) s z (rankIndexWithFallback _ q))
    (measurable_indexedOrientedEigenpair (left q))).comp measurable_fst

def periodicOrderedEntropyPowerCovariances (p : I → ℕ) (left : ℕ → Bool) (s : ℝ) (z : ℂ)
    (x : FullAnchorInput (W + 1) L) : ℕ → GaussianCovarianceCone (Option I) :=
  fun q ↦ siteEntropyPowerProjectorCovariance p (markedBlockMass (periodicOrderedEigenpair left s z x q).2)

theorem measurable_periodicOrderedEntropyPowerCovariances (p : I → ℕ) (left : ℕ → Bool) (s : ℝ) (z : ℂ) :
    Measurable (periodicOrderedEntropyPowerCovariances (W := W) (L := L) p left s z) :=
  Measurable.of_eval fun q ↦ (measurable_siteEntropyPowerProjectorCovariance p).comp
    (Measurable.of_eval fun b ↦ (continuous_markedBlockMass b).measurable.comp
      (measurable_snd.comp (measurable_periodicOrderedEigenpair left s z q)))

omit [DecidableEq I] in
def periodicOrderedEntropyPowerObservation (R : FullAnchorInput (W + 1) L → X)
    (p : I → ℕ) (left : ℕ → Bool) (s : ℝ) (z : ℂ) (x : FullAnchorInput (W + 1) L) :
    X × (ℕ → EuclideanSpace ℝ (Option I)) :=
  (R x, fun q ↦ markedSiteEntropyPowerVector p W (periodicOrderedEigenpair left s z x q).2)

omit [DecidableEq I] in
theorem measurable_periodicOrderedEntropyPowerObservation [MeasurableSpace X]
    {R : FullAnchorInput (W + 1) L → X} (hR : Measurable R)
    (p : I → ℕ) (left : ℕ → Bool) (s : ℝ) (z : ℂ) :
    Measurable (periodicOrderedEntropyPowerObservation R p left s z) :=
  hR.prodMk (Measurable.of_eval fun q ↦ (measurable_markedSiteEntropyPowerVector p W).comp
    (measurable_snd.comp (measurable_periodicOrderedEigenpair left s z q)))

theorem periodicRankFullScoreCovariance_eq_orderedEntropyPowerPrefix
    (p : I → ℕ) (left : ℕ → Bool) (s : ℝ) (z : ℂ) (x : FullAnchorInput (W + 1) L) (m : ℕ) :
    periodicRankFullScoreCovariance
      (reindexedSphericalEntropyPowerCovariance p (Prod.snd : Fin m × Option I → Option I))
      (entropyPowerWeightOrder p ∘ Prod.snd) Prod.fst (fun i ↦ left i.val) s z (fun i ↦ rankIndexWithFallback _ i.val) x =
      rankBlockCovariance (fun i : Fin m ↦ periodicOrderedEntropyPowerCovariances p left s z x i.val) := by
  apply Subtype.ext
  ext a b
  rcases a with ⟨a, i⟩
  rcases b with ⟨b, j⟩
  rw [periodicRankFullScoreCovariance, groupedScoreCovariance_apply]
  by_cases h : a = b
  · subst b
    simp only [rankBlockCovariance, rankBlockCovarianceMatrix, ite_true]
    rfl
  · rw [ite_eq_right h]
    change 0 = if a = b then _ else _
    rw [ite_eq_right h]

omit [DecidableEq I] in
theorem periodicGroupedFullEntropyPower_split_eq_orderedPrefix
    (R : FullAnchorInput (W + 1) L → X) (p : I → ℕ) (left : ℕ → Bool) (s : ℝ) (z : ℂ) (m : ℕ)
    (x : FullAnchorInput (W + 1) L) :
    (Prod.map id splitGaussianRanks)
      (periodicGroupedFullScoreObservation R (entropyPowerWeightOrder p ∘ Prod.snd) Prod.fst
        (reindexedSphericalEntropyPowerFluctuation p (Prod.snd : Fin m × Option I → Option I) W)
        (fun i ↦ left i.val) s z (fun i ↦ rankIndexWithFallback _ i.val) x) =
      readOrderedPrefix m (periodicOrderedEntropyPowerObservation R p left s z x) := rfl

theorem ae_periodicOrderedEigenpair_has_nonzero_blockMass (hL : 4 ≤ L)
    (left : ℕ → Bool) (s : ℝ) (z : ℂ) :
    ∀ᵐ x ∂fullOrientedLineAnchorLaw (W + 1) L, ∀ q,
      ∃ b, markedBlockMass (periodicOrderedEigenpair left s z x q).2 b ≠ 0 := by
  have h := ae_familyLineAnchorLaw_has_positiveBlockVectors (Nat.succ_pos W) hL
    (fun j : OrientedLineLabels (W + 1) L ↦ j.1) (select := fun j _ ↦ j.2) (fun _ ↦ measurable_const)
  filter_upwards [h] with x hx
  intro q
  let j : OrientedLineLabels (W + 1) L :=
    (left q, periodicRadialRankLineIndex (left q) s z (rankIndexWithFallback _ q) x.1)
  obtain ⟨v, hv, hMass⟩ := hx j
  refine ⟨0, ?_⟩
  change markedBlockMass (indexedOrientedEigenpair j.1 j.2 x.1).2 0 ≠ 0
  rw [hv, markedBlockMass_lineProjector]
  exact (hMass 0).ne'

theorem ae_periodicOrderedEntropyPowerCovariances_mem_entryBox (hL : 4 ≤ L)
    (p : I → ℕ) (left : ℕ → Bool) (s : ℝ) (z : ℂ) :
    ∀ᵐ x ∂fullOrientedLineAnchorLaw (W + 1) L, ∀ q,
      periodicOrderedEntropyPowerCovariances p left s z x q ∈
        gaussianCovarianceEntryBox (sphericalEntropyPowerCovariance p) := by
  filter_upwards [ae_periodicOrderedEigenpair_has_nonzero_blockMass hL left s z] with x hx
  intro q
  obtain ⟨b, hb⟩ := hx q
  apply profileGaussianCovariance_mem_entryBox
  exact fun i ↦ sum_unitBlockPowerWeights_sq (entropyPowerWeightOrder p i)
    (markedBlockMass (periodicOrderedEigenpair left s z x q).2) hb

end NHBandPoisson
