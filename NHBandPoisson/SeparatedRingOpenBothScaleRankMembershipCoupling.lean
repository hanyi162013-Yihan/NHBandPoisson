module

public import NHBandPoisson.SeparatedRingOpenBothScaleOrderedBorelCountCoupling
public import NHBandPoisson.RadialRankWindowMembership

/-! Prescribed Borel membership tests for individual radial ranks
eventually agree under the same Poisson coupling, even for unbounded sets. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

private abbrev RankWindowLabel := Sum ℕ ((ℚ × ℚ) × Option ℕ)

private def rankMembershipWindows (B U : ℕ → Set ℂ) : RankWindowLabel → Set ℂ
  | .inl j => B j
  | .inr (r, none) => rationalRadialShell r
  | .inr (r, some j) => rationalRadialShell r ∩ U j

private theorem measurableSet_rankMembershipWindows {B U : ℕ → Set ℂ}
    (hB : ∀ j, MeasurableSet (B j)) (hU : ∀ j, MeasurableSet (U j))
    (tag : RankWindowLabel) : MeasurableSet (rankMembershipWindows B U tag) := by
  rcases tag with j | ⟨r, j⟩
  · exact hB j
  · cases j with
    | none => exact (isOpen_rationalRadialShell r).measurableSet
    | some j => exact (isOpen_rationalRadialShell r).measurableSet.inter (hU j)

private theorem isBounded_rankMembershipWindows {B U : ℕ → Set ℂ}
    (hB : ∀ j, Bornology.IsBounded (B j)) (tag : RankWindowLabel) :
    Bornology.IsBounded (rankMembershipWindows B U tag) := by
  rcases tag with j | ⟨r, j⟩
  · exact hB j
  · cases j with
    | none => exact isBounded_rationalRadialShell r
    | some _ => exact (isBounded_rationalRadialShell r).subset inter_subset_left

def BulkSeparatedRingOpenBothScaleRankMembershipCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
        (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0) →
        (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
        ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
          ∀ (B : C → ℕ → Set ℂ), (∀ c j, MeasurableSet (B c j)) → (∀ c j, Bornology.IsBounded (B c j)) →
          ∀ (U : C → ℕ → Set ℂ), (∀ c j, MeasurableSet (U c j)) →
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          let v n c := z n + a n c / (s n : ℂ)
          let t n (native : Bool) c := if native then
            Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (v n c)) else s n
          ∃ P : Measure (((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))),
            P.map (fun p ↦ p.1.1) = independentPlanarPoissonSampleLaw C ∧
            (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
            (∀ n, P.map (fun p ↦ (p.2 n, cutPeriodicWrap (p.2 n))) =
              (matrixLaw (W n) (L n)).map (fun A ↦ (A, cutPeriodicWrap A))) ∧
            ∀ᵐ p ∂P, ∀ (b native : Bool),
              Tendsto (fun n ↦ jointScaledBandConfiguration (t n native) (v n) (cutPairView (p.2 n) b))
                atTop (𝓝 (fun c ↦ PlanarPoissonSample.configuration (p.1.1 c))) ∧
              Tendsto
              (fun n ↦ locallyUnfoldedSeparatedOrderedCountGeometry (t n native) (v n) B (cutPairView (p.2 n) b))
              atTop (𝓝 (separatedPoissonOrderedCountGeometry B p.1.1)) ∧
              ∀ c q j, ∀ᶠ n in atTop,
                rankedUnfoldedBandSpectrum (t n native c) (v n c) (cutPairView (p.2 n) b) q ∈ U c j ↔
                  PlanarPoissonSample.radialSpectralPoint (p.1.1 c) q ∈ U c j

set_option maxHeartbeats 13000000 in
theorem bulkSeparatedRingOpenBothScaleRankMembershipCoupling_of_vagueCoupling
    (hCoupling : BulkSeparatedRingOpenBothScaleVagueOrderedBorelCountCoupling.{u}) :
    BulkSeparatedRingOpenBothScaleRankMembershipCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz B hB hBb U hU s v t
  obtain ⟨e, he⟩ := exists_surjective_nat RankWindowLabel
  let windows (c : C) (j : ℕ) := rankMembershipWindows (B c) (U c) (e j)
  have hWindows c j := measurableSet_rankMembershipWindows (hB c) (hU c) (e j)
  have hWindowsB c j := isBounded_rankMembershipWindows (U := U c) (hBb c) (e j)
  obtain ⟨P, hTarget, hSource, hPair, hAS⟩ :=
    hCoupling δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz windows hWindows hWindowsB
  let S := ((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let O (p : S) := p.1.1
  have hO : MeasurePreserving O P (independentPlanarPoissonSampleLaw C) :=
    ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hGood : ∀ᵐ p ∂P, ∀ c : C,
      StrictMono (fun q ↦ ‖PlanarPoissonSample.radialSpectralPoint (O p c) q‖) ∧
      PlanarPoissonSample.atoms (O p c) = Measure.sum
        (fun q : ℕ ↦ Measure.dirac (PlanarPoissonSample.radialSpectralPoint (O p c) q)) := by
    apply ae_all_iff.mpr
    intro c
    have hState : MeasurePreserving (fun x : C → PlanarPoissonSample.State ↦ x c)
        (independentPlanarPoissonSampleLaw C) PlanarPoissonSample.law :=
      ⟨measurable_pi_apply c, map_independentPlanarPoissonSampleLaw_eval c⟩
    exact (hState.comp hO).quasiMeasurePreserving.ae
      ((PlanarPoissonSample.ae_radialLabel_strictMono_and_range.mono fun _ h ↦ h.1).and
        PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint)
  refine ⟨P, hTarget, hSource, hPair, ?_⟩
  filter_upwards [hAS, hGood] with p hp hPoisson b native
  let X n (c : C) (i : Fin (Fintype.card (Site (W n) (L n)))) :=
    (t n native c : ℂ) * (orderedEigenvalues (cutPairView (p.2 n) b) i - v n c)
  have hRankAll : Tendsto (fun n c ↦ rankedUnfoldedBandSpectrum (t n native c) (v n c) (cutPairView (p.2 n) b))
      atTop (𝓝 (fun c ↦ PlanarPoissonSample.radialSpectralPoint (O p c))) := (hp b native).2.fst_nhds
  have hRank (c : C) := tendsto_pi_nhds.mp hRankAll c
  have hCountAll : Tendsto (fun n c j ↦ finitePointWindowCount (X n c) (windows c j))
      atTop (𝓝 (fun c j ↦ PlanarPoissonSample.borelWindowCount (windows c j) (O p c))) := (hp b native).2.snd_nhds
  have hTag (c : C) (tag : RankWindowLabel) :
      Tendsto (fun n ↦ finitePointWindowCount (X n c) (rankMembershipWindows (B c) (U c) tag))
        atTop (𝓝 (PlanarPoissonSample.borelWindowCount (rankMembershipWindows (B c) (U c) tag) (O p c))) := by
    obtain ⟨j, rfl⟩ := he tag
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hCountAll c) j
  refine ⟨(hp b native).1, (tendsto_pi_nhds.mpr hRank).prodMk_nhds ?_, ?_⟩
  · exact tendsto_pi_nhds.mpr fun c ↦ tendsto_pi_nhds.mpr fun j ↦ hTag c (.inl j)
  intro c q j
  have hDim : Tendsto (fun n ↦ Fintype.card (Fin (Fintype.card (Site (W n) (L n))))) atTop atTop := by
    simpa only [Fintype.card_fin, card_site] using hN
  apply PlanarPoissonSample.eventually_rankedReadout_mem_iff_of_compatible_shellCounts
    (fun n ↦ X n c) (O p c) hDim (hPoisson c).1 (hPoisson c).2 (hRank c) (hU c j)
  · intro r
    have h := hTag c (.inr (r, none))
    rw [nhds_discrete, tendsto_pure] at h
    exact h
  · intro r
    have h := hTag c (.inr (r, some j))
    rw [nhds_discrete, tendsto_pure] at h
    exact h

end NHBandPoisson
