module

public import NHBandPoisson.PeriodicFullParticipationLimit
public import NHBandPoisson.PeriodicOrderedAnchorDirectionLaw

/-! The entire ordered sequence of whole-eigenvector participation
marks converges jointly with the sampled spectral and profile geometry. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

variable {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site (W + 1) L))]

def periodicOrderedFullParticipationObservation (left : ℕ → Bool) (s : ℝ) (z : ℂ)
    (p : FullAnchorInput (W + 1) L) : SampledAnchorProfileJointObservation × (ℕ → ℝ) :=
  (periodicSampledAnchorProfileJointObservation s z p, fun q ↦
    centeredMarkedSiteParticipation W (indexedOrientedEigenpair (left q)
      (periodicRadialRankLineIndex (left q) s z (rankIndexWithFallback _ q) p.1) p.1).2)

theorem measurable_periodicOrderedFullParticipationObservation (left : ℕ → Bool) (s : ℝ) (z : ℂ) :
    Measurable (periodicOrderedFullParticipationObservation (W := W) (L := L) left s z) :=
  (measurable_periodicSampledAnchorProfileJointObservation s z).prodMk
    (Measurable.of_eval fun q ↦ (measurable_centeredMarkedSiteParticipation W).comp
      (measurable_snd.comp ((measurable_selectedReadout
        (measurable_periodicRadialRankLineIndex (left q) s z (rankIndexWithFallback _ q))
        (measurable_indexedOrientedEigenpair (left q))).comp measurable_fst)))

theorem map_periodicOrderedFullParticipationLaw_prefix (left : ℕ → Bool) (s : ℝ) (z : ℂ) (m : ℕ) :
    (observationLaw (fullOrientedLineAnchorLaw (W + 1) L)
      (measurable_periodicOrderedFullParticipationObservation left s z)).map (readOrderedPrefix m) =
      observationLaw (fullOrientedLineAnchorLaw (W + 1) L)
        (measurable_periodicRankFullParticipationObservation (fun i : Fin m ↦ left i.val) s z
          (fun i ↦ rankIndexWithFallback _ i.val)) := by
  apply ProbabilityMeasure.toMeasure_injective
  let R := periodicOrderedFullParticipationObservation (W := W) (L := L) left s z
  let P := readOrderedPrefix (X := SampledAnchorProfileJointObservation) (Y := ℝ) m
  have hP : Measurable P :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦ (measurable_pi_apply i.val).comp measurable_snd)
  change ((fullOrientedLineAnchorLaw (W + 1) L).map R).map P = _
  rw [Measure.map_map hP (measurable_periodicOrderedFullParticipationObservation left s z)]
  rfl

def BulkPeriodicOrderedFullParticipationLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ, ∀ hL : (∀ n, 4 ≤ L n),
    Tendsto W atTop atTop → Tendsto (fun n ↦ (W n + 1) * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n + 1) ((W n + 1) * L n)) atTop (𝓝 0) →
    ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) → ∀ left : ℕ → Bool,
      let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
      let : ∀ n, NeZero (Fintype.card (Site (W n + 1) (L n))) :=
        fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos (L n))).ne'⟩
      let s n := Real.sqrt (((((W n + 1) * L n) : ℕ) : ℝ) * bulkMeanDensityLimit (W n + 1) (z n))
      Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n + 1) (L n))
        (measurable_periodicOrderedFullParticipationObservation left (s n) (z n))) atTop
        (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
          (iidOrderedAnchorDirectionLaw participationGaussianLaw)))

theorem bulkPeriodicOrderedFullParticipationLaw_of_finiteLaw
    (hFinite : BulkPeriodicFullParticipationLaw) : BulkPeriodicOrderedFullParticipationLaw := by
  intro δ hδ hδ' W L hL hW hN hScale z hz left _ _ s
  apply tendsto_probabilityMeasure_of_orderedPrefixes
  intro m
  simp_rw [map_periodicOrderedFullParticipationLaw_prefix, map_poissonFullAnchor_iidOrderedDirectionLaw_prefix]
  have hr : ∀ᶠ n in atTop, ∀ i : Fin m,
      (rankIndexWithFallback (Fintype.card (Site (W n + 1) (L n))) i.val).val = i.val := by
    filter_upwards [hN.eventually_ge_atTop m] with n hn i
    apply rankIndexWithFallback_val_eq
    rw [card_site]
    exact i.isLt.trans_le hn
  exact hFinite δ hδ hδ' W L hL hW hN hScale z hz m Fin.val Fin.val_injective
    (fun _ i ↦ rankIndexWithFallback _ i.val) hr (fun i ↦ left i.val)

end NHBandPoisson
