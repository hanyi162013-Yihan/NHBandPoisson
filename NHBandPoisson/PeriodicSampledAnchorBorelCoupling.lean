module

public import NHBandPoisson.PeriodicSampledAnchorProjection
public import NHBandPoisson.MarkedSpectralCouplingEventVariation
public import NHBandPoisson.ObservationCouplingWithLabels

/-! The entire sampled-anchor profile process can be coupled
with eventual exact counts in any prescribed bounded Borel windows. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicSampledAnchorProfileBorelCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ B : ℕ → Set ℂ, (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
        let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
        let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
          fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
        let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
        ∃ P : Measure (FullAnchorCouplingSpace W L),
          P.map (fun p ↦ p.1.1) = MarkedPoissonSample.law ∧
            (∀ n, P.map (fun p ↦ p.2 n) = fullOrientedLineAnchorLaw (W n) (L n)) ∧
            ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicSampledAnchorProfileJointObservation (s n) (z n) (p.2 n)) atTop
              (𝓝 (poissonSampledAnchorProfileJointObservation p.1.1)) ∧
              ∀ i, ∀ᶠ n in atTop, scaledBandWindowCount (s n) (z n) (B i) (p.2 n).1 =
                MarkedPoissonSample.spectralWindowCount (B i) p.1.1

theorem bulkPeriodicSampledAnchorProfileBorelCoupling_of_joint_and_mean
    (hCoupling : BulkPeriodicSampledAnchorProfileJointCoupling)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicSampledAnchorProfileBorelCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  obtain ⟨P, hTarget, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  let φ n (p : FullAnchorCouplingSpace W L) := (π n p).1
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have hφ n : Measurable (φ n) := measurable_fst.comp (hπ n)
  have hMatrix n : P.map (φ n) = matrixLaw (W n) (L n) := by
    change P.map (Prod.fst ∘ π n) = _
    rw [← Measure.map_map measurable_fst (hπ n), hFull n, map_fst_fullOrientedLineAnchorLaw]
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let F n := periodicSampledAnchorProfileJointObservation (W := W n) (L := L n) (s n) (z n)
  let G := poissonSampledAnchorProfileJointObservation
  let U n i (p : FullAnchorInput (W n) (L n)) := scaledBandWindowCount (s n) (z n) (B i) p.1
  let V i := MarkedPoissonSample.spectralWindowCount (B i)
  have hF n : Measurable (F n) := measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)
  have hG : Measurable G := measurable_poissonSampledAnchorProfileJointObservation
  have hU n i : Measurable (U n i) :=
    (measurable_scaledBandWindowCount (s n) (z n) (hB i)).comp measurable_fst
  have hV i : Measurable (V i) := MarkedPoissonSample.measurable_spectralWindowCount (hB i)
  have hMatch i : Tendsto (fun n ↦ P.real {p | U n i (π n p) ≠ V i (τ p)}) atTop (𝓝 0) := by
    apply tendsto_real_discreteMismatch_of_event_variation P
      (fun n ↦ (hU n i).comp (hπ n)) ((hV i).comp hτ)
    intro m
    exact tendsto_real_countEvent_symmDiff_of_continuityWindows hMean hδ hδ' W L hW hL hN hScale z hz
      P hτ hφ hTarget hMatrix (hB i) (hBb i) m
      (fun hC hCb hFront ↦ ae_eventually_sampledAnchorSpectralCounts_agree s z P hTarget
        (hAS.mono fun _ h ↦ h.snd_nhds) hC hCb hFront)
  exact exists_fullSequenceObservationCoupling_with_countableLabels_of_pseudometrizable
    μ ν F hF G hG U hU V hV P hTarget hFull hAS hMatch

end NHBandPoisson
