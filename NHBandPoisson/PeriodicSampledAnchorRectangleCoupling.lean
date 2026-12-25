module

public import NHBandPoisson.PeriodicSampledAnchorBorelCoupling
public import NHBandPoisson.PeriodicSampledAnchorRectangleCounts
public import NHBandPoisson.PoissonSummableWindowApproximation

/-! Exact counts in sampled-anchor rectangles on a full-sequence
coupling. The spectral sides can be arbitrary bounded Borel sets. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicSampledAnchorRectangleCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (B : ℕ → Set ℂ) (T : ℕ → Set ℝ) (b : ℕ → Bool),
        (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
        (∀ i, MeasurableSet (T i)) → (∀ i, Bornology.IsBounded (T i)) →
        (∀ i, uniformBlockLocationLaw (frontier (T i)) = 0) →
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
                MarkedPoissonSample.spectralWindowCount (B i) p.1.1 ∧
                periodicSampledAnchorRectangleCount (b i) (s n) (z n) (B i) (T i) (p.2 n) =
                  markedVagueCount (orientedSpectralWindow (b i) (B i) (T i))
                    (MarkedPoissonSample.configuration p.1.1)

theorem bulkPeriodicSampledAnchorRectangleCoupling_of_borelCoupling
    (hCoupling : BulkPeriodicSampledAnchorProfileBorelCoupling) :
    BulkPeriodicSampledAnchorRectangleCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B T b hB hBb hT hTb hFrontT
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  choose C hC hFrontC hAvoid using fun i ↦ MarkedPoissonSample.exists_compact_spectralWindowApproximation (hB i) (hBb i)
  let U (i : ℕ) : ℕ → Set ℂ
    | 0 => B i
    | k + 1 => B i ∆ C i k
  have hU i k : MeasurableSet (U i k) := by
    cases k with
    | zero => exact hB i
    | succ k => exact (hB i).symmDiff (hC i k).measurableSet
  have hUb i k : Bornology.IsBounded (U i k) := by
    cases k with
    | zero => exact hBb i
    | succ k => exact ((hBb i).union (hC i k).isBounded).subset symmDiff_subset_union
  let S (a : ℕ) := U a.unpair.1 a.unpair.2
  obtain ⟨P, hTarget, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz S
    (fun a ↦ hU a.unpair.1 a.unpair.2) (fun a ↦ hUb a.unpair.1 a.unpair.2)
  refine ⟨P, hTarget, hFull, ?_⟩
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hFree (i : ℕ) := ae_of_ae_map hτ.aemeasurable (hTarget.symm ▸ hAvoid i)
  have hMatch (i k : ℕ) := ae_eventually_sampledAnchorRectangleCounts_agree s z P hTarget
    (hAS.mono fun _ h ↦ h.1.snd_nhds) (b i) (hC i k).measurableSet (hC i k).isBounded (hFrontC i k)
    (hT i) (hTb i) (hFrontT i)
  filter_upwards [hAS, ae_all_iff.mpr hFree, ae_all_iff.mpr (fun i ↦ ae_all_iff.mpr (hMatch i))]
    with p hp hZero hRect
  refine ⟨hp.1, fun i ↦ ?_⟩
  obtain ⟨k, hk⟩ := (hZero i).exists
  have hBMatch := hp.2 (Nat.pair i 0)
  have hUMatch := hp.2 (Nat.pair i (k + 1))
  simp only [S, Nat.unpair_pair, U] at hBMatch hUMatch
  filter_upwards [hBMatch, hUMatch, hRect i k] with n hBn hUn hRn
  refine ⟨hBn, ?_⟩
  have hUn' : scaledBandWindowCount (s n) (z n) (B i ∆ C i k) (p.2 n).1 = 0 := hUn.trans hk
  exact (periodicSampledAnchorRectangleCount_eq_of_no_spectralPoints (b i) (s n) (z n) (p.2 n)
    (hB i) (hC i k).measurableSet (T i) hUn').trans
    (hRn.trans (MarkedPoissonSample.markedVagueCount_configuration_eq_of_no_spectralPoints (τ p) (b i)
      (hB i) (hC i k).measurableSet (hBb i) (hC i k).isBounded (T i) hk).symm)

end NHBandPoisson
