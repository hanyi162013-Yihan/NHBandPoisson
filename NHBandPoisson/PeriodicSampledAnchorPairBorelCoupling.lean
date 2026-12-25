module

public import NHBandPoisson.PeriodicSampledAnchorPairMismatch
public import NHBandPoisson.ObservationCouplingWithLabels

/-! The full sampled-anchor process couples with exact eventual
counts in any countable family of bounded spectral-location windows
whose location sections are almost everywhere continuity sets. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicSampledAnchorPairBorelCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (b : ℕ → Bool) (R : ℕ → ℝ) (D : ℕ → Set (ℂ × ℝ)),
        (∀ i, 0 ≤ R i) → (∀ i, MeasurableSet (D i)) →
        (∀ i, D i ⊆ closedBall (0 : ℂ) (R i) ×ˢ univ) →
        (∀ i, ∀ᵐ w ∂(volume : Measure ℂ), uniformBlockLocationLaw (frontier (Prod.mk w ⁻¹' D i)) = 0) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        ∃ P : Measure (FullAnchorCouplingSpace W L),
          P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
            (∀ n, P.map (fun p ↦ p.2 n) = fullOrientedLineAnchorLaw (W n) (L n)) ∧
            ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicSampledAnchorProfileJointObservation (s n) (z n) (p.2 n)) atTop
              (𝓝 (poissonSampledAnchorProfileJointObservation p.1.1)) ∧
              ∀ i, ∀ᶠ n in atTop, periodicSampledAnchorPairCount (b i) (s n) (z n) (D i) (p.2 n) =
                MarkedPoissonSample.orientedPairCount (b i) (D i) p.1.1

theorem bulkPeriodicSampledAnchorPairBorelCoupling_of_joint_and_mean
    (hCoupling : BulkPeriodicSampledAnchorProfileJointCoupling)
    (hMean : BulkPeriodicSampledAnchorPairMean) : BulkPeriodicSampledAnchorPairBorelCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz b R D hR hD hSub hFront
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  obtain ⟨P, hTarget, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : Measurable (fun p : FullAnchorCouplingSpace W L ↦ p.1.1) := measurable_fst.comp measurable_fst
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let F n := periodicSampledAnchorProfileJointObservation (W := W n) (L := L n) (s n) (z n)
  let G := poissonSampledAnchorProfileJointObservation
  let U n i := periodicSampledAnchorPairCount (W := W n) (L := L n) (b i) (s n) (z n) (D i)
  let V i := MarkedPoissonSample.orientedPairCount (b i) (D i)
  have hF n : Measurable (F n) := measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)
  have hG : Measurable G := measurable_poissonSampledAnchorProfileJointObservation
  have hU n i : Measurable (U n i) := measurable_periodicSampledAnchorPairCount (b i) (s n) (z n) (hD i)
  have hV i : Measurable (V i) := MarkedPoissonSample.measurable_orientedPairCount (b i) (hD i)
  have hMatch i : Tendsto (fun n ↦ P.real {p | U n i (p.2 n) ≠ V i p.1.1}) atTop (𝓝 0) :=
    tendsto_real_sampledAnchorPairCountMismatch hMean hδ hδ' W L hW hL hN hScale z hz P hTarget hFull
      (b i) (R i) (hR i) (hD i) (hSub i) (hFront i) (hAS.mono fun _ h ↦ h.snd_nhds)
  exact exists_fullSequenceObservationCoupling_with_countableLabels_of_pseudometrizable
    μ ν F hF G hG U hU V hV P hTarget hFull hAS hMatch

end NHBandPoisson
