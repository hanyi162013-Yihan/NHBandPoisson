module

public import NHBandPoisson.MovingClusteredRingOpenPoissonCoupling
public import NHBandPoisson.FiniteRankedReadoutVagueLimit
public import NHBandPoisson.PoissonTranslatedRankMembership

/-! Every moving center has its own radial ordering of the shared
cluster configuration. Prescribed Borel rank memberships agree
eventually under the same full-sequence ring and open coupling. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

private abbrev ClusterWindowLabel := Sum ℕ ((ℚ × ℚ) × Option ℕ)

private def clusterRankWindows (B U : ℕ → Set ℂ) : ClusterWindowLabel → Set ℂ
  | .inl m => B m
  | .inr (r, none) => rationalRadialShell r
  | .inr (r, some m) => rationalRadialShell r ∩ U m

private theorem measurableSet_clusterRankWindows {B U : ℕ → Set ℂ}
    (hB : ∀ m, MeasurableSet (B m)) (hU : ∀ m, MeasurableSet (U m))
    (tag : ClusterWindowLabel) : MeasurableSet (clusterRankWindows B U tag) := by
  rcases tag with m | ⟨r, m⟩
  · exact hB m
  · cases m with
    | none => exact (isOpen_rationalRadialShell r).measurableSet
    | some m => exact (isOpen_rationalRadialShell r).measurableSet.inter (hU m)

private theorem isBounded_clusterRankWindows {B U : ℕ → Set ℂ}
    (hB : ∀ m, Bornology.IsBounded (B m)) (tag : ClusterWindowLabel) :
    Bornology.IsBounded (clusterRankWindows B U tag) := by
  rcases tag with m | ⟨r, m⟩
  · exact hB m
  · cases m with
    | none => exact isBounded_rationalRadialShell r
    | some _ => exact (isBounded_rationalRadialShell r).subset inter_subset_left

def BulkMovingClusteredRingOpenRankMembershipCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
        (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0) →
        (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
        ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
          ∀ (J : Type u) [Countable J] (d : C → J → ℂ) (e : ℕ → C → J → ℂ),
            (∀ c j, Tendsto (fun n ↦ e n c j) atTop (𝓝 (d c j))) →
            ∀ (B : C × J → ℕ → Set ℂ) (hB : ∀ j m, MeasurableSet (B j m)),
              (∀ j m, Bornology.IsBounded (B j m)) →
            ∀ (U : C × J → ℕ → Set ℂ), (∀ j m, MeasurableSet (U j m)) →
            let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
            let v n c := z n + a n c / (s n : ℂ)
            let w n (j : C × J) := v n j.1 + e n j.1 j.2 / (s n : ℂ)
            let t n (native : Bool) (j : C × J) := if native then
              Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (w n j)) else s n
            ∃ P : Measure (((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))),
              P.map (fun p ↦ p.1.1) = independentPlanarPoissonSampleLaw C ∧
              (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
              (∀ n, P.map (fun p ↦ (p.2 n, cutPeriodicWrap (p.2 n))) =
                (matrixLaw (W n) (L n)).map (fun A ↦ (A, cutPeriodicWrap A))) ∧
              ∀ᵐ p ∂P, ∀ view native : Bool,
                Tendsto (fun n ↦ jointScaledBandConfiguration (t n native) (w n) (cutPairView (p.2 n) view))
                  atTop (𝓝 (fun j ↦ PlanarVagueMeasure.translate (d j.1 j.2)
                    (PlanarPoissonSample.configuration (p.1.1 j.1)))) ∧
                Tendsto (fun n j ↦ rankedUnfoldedBandSpectrum (t n native j) (w n j) (cutPairView (p.2 n) view))
                  atTop (𝓝 (fun j ↦ PlanarPoissonSample.translatedRadialSpectralPoint (d j.1 j.2) (p.1.1 j.1))) ∧
                (∀ (j : C × J) (m : ℕ), ∀ᶠ n in atTop,
                  scaledBandWindowCount (t n native j) (w n j) (B j m) (cutPairView (p.2 n) view) =
                    PlanarPoissonSample.borelWindowCount (translatedWindow (d j.1 j.2) (B j m)) (p.1.1 j.1)) ∧
                ∀ (j : C × J) (q m : ℕ), ∀ᶠ n in atTop,
                  rankedUnfoldedBandSpectrum (t n native j) (w n j) (cutPairView (p.2 n) view) q ∈ U j m ↔
                    PlanarPoissonSample.translatedRadialSpectralPoint (d j.1 j.2) (p.1.1 j.1) q ∈ U j m

set_option maxHeartbeats 14000000 in
theorem bulkMovingClusteredRingOpenRankMembershipCoupling_of_vague
    (hCoupling : BulkMovingClusteredRingOpenVagueBorelCountCoupling.{u}) :
    BulkMovingClusteredRingOpenRankMembershipCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz J _ d e he B hB hBb U hU s v w t
  obtain ⟨tag, hTag⟩ := exists_surjective_nat ClusterWindowLabel
  let windows (j : C × J) (m : ℕ) := clusterRankWindows (B j) (U j) (tag m)
  have hWindow j m : MeasurableSet (windows j m) := measurableSet_clusterRankWindows (hB j) (hU j) (tag m)
  have hWindowB j m : Bornology.IsBounded (windows j m) :=
    isBounded_clusterRankWindows (U := U j) (hBb j) (tag m)
  obtain ⟨P, hTarget, hSource, hPair, hAS⟩ :=
    hCoupling δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz J d e he windows hWindow hWindowB
  let S := ((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let O (p : S) := p.1.1
  have hO : MeasurePreserving O P (independentPlanarPoissonSampleLaw C) :=
    ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hGood : ∀ᵐ p ∂P, ∀ j : C × J,
      StrictMono (fun q ↦ ‖PlanarPoissonSample.translatedRadialSpectralPoint (d j.1 j.2) (O p j.1) q‖) ∧
      (PlanarVagueMeasure.translate (d j.1 j.2) (PlanarPoissonSample.configuration (O p j.1))).measure =
        Measure.sum (fun q ↦ Measure.dirac (PlanarPoissonSample.translatedRadialSpectralPoint (d j.1 j.2) (O p j.1) q)) := by
    apply ae_all_iff.mpr
    intro j
    have hState : MeasurePreserving (fun x : C → PlanarPoissonSample.State ↦ x j.1)
        (independentPlanarPoissonSampleLaw C) PlanarPoissonSample.law :=
      ⟨measurable_pi_apply j.1, map_independentPlanarPoissonSampleLaw_eval j.1⟩
    exact (hState.comp hO).quasiMeasurePreserving.ae
      (PlanarPoissonSample.ae_translatedRadialSpectralPoint_order_and_atoms (d j.1 j.2))
  refine ⟨P, hTarget, hSource, hPair, ?_⟩
  filter_upwards [hAS, hGood] with p hp hGoodP view native
  let X (n : ℕ) (j : C × J) (i : Fin (Fintype.card (Site (W n) (L n)))) :=
    (t n native j : ℂ) * (orderedEigenvalues (cutPairView (p.2 n) view) i - w n j)
  have hRank j : Tendsto
      (fun n ↦ rankedUnfoldedBandSpectrum (t n native j) (w n j) (cutPairView (p.2 n) view))
      atTop (𝓝 (PlanarPoissonSample.translatedRadialSpectralPoint (d j.1 j.2) (O p j.1))) :=
    tendsto_finiteRankedReadout_of_vague (fun n ↦ X n j)
      (tendsto_pi_nhds.mp (hp view native).1 j) (hGoodP j).1 (hGoodP j).2
  have hCount (j : C × J) (k : ClusterWindowLabel) : ∀ᶠ n in atTop,
      finitePointWindowCount (X n j) (clusterRankWindows (B j) (U j) k) =
        PlanarPoissonSample.borelWindowCount
          (translatedWindow (d j.1 j.2) (clusterRankWindows (B j) (U j) k)) (O p j.1) := by
    obtain ⟨m, rfl⟩ := hTag k
    exact (hp view native).2 j m
  refine ⟨(hp view native).1, tendsto_pi_nhds.mpr hRank, fun j m ↦ hCount j (.inl m), ?_⟩
  intro j q m
  have hDim : Tendsto (fun n ↦ Fintype.card (Fin (Fintype.card (Site (W n) (L n))))) atTop atTop := by
    simpa only [Fintype.card_fin, card_site] using hN
  exact PlanarPoissonSample.eventually_translatedRankedReadout_mem_iff_of_shellCounts
    (fun n ↦ X n j) (O p j.1) (d j.1 j.2) hDim (hGoodP j).1 (hGoodP j).2
    (hRank j) (hU j m) (fun r ↦ hCount j (.inr (r, none))) (fun r ↦ hCount j (.inr (r, some m))) q

end NHBandPoisson
