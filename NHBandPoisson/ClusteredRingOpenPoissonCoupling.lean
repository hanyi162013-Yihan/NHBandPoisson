module

public import NHBandPoisson.PlanarVagueTranslation
public import NHBandPoisson.SeparatedRingOpenBothScaleOrderedBorelCountCoupling
public import NHBandPoisson.RecenteredWindowConfigurationLaw
public import NHBandPoisson.SeparatedNaturalUnfoldingLimit

/-! Nearby centers within a cluster observe translated copies of one
Poisson sample. Different clusters retain the independent anchor samples
on the same ring and open-chain coupling. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

theorem scaledBandWindowCount_recenter {W L : ℕ} (s : ℝ) (hs : s ≠ 0) (z a : ℂ)
    (B : Set ℂ) (A : BandMatrix W L) :
    scaledBandWindowCount s (z + a / (s : ℂ)) B A = scaledBandWindowCount s z (translatedWindow a B) A := by
  classical
  unfold scaledBandWindowCount finitePointWindowCount
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, translatedWindow_eq_preimage, mem_preimage,
    complex_mul_sub_recentered s hs]

theorem scaledBandConfiguration_recenter {W L : ℕ} (s : ℝ) (hs : s ≠ 0) (z a : ℂ)
    (A : BandMatrix W L) :
    PlanarVagueMeasure.ofFinite (fun j ↦ (s : ℂ) * (orderedEigenvalues A j - (z + a / (s : ℂ)))) =
      PlanarVagueMeasure.translate a
        (PlanarVagueMeasure.ofFinite (fun j ↦ (s : ℂ) * (orderedEigenvalues A j - z))) := by
  rw [PlanarVagueMeasure.translate_ofFinite]
  congr 1
  funext j
  exact complex_mul_sub_recentered s hs (orderedEigenvalues A j) z a

def BulkClusteredRingOpenBorelCountCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∀ W L : ℕ → ℕ, (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) →
      Tendsto (fun n ↦ W n * L n) atTop atTop →
      Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
      ∀ (C : Type u) [Countable C], ∀ (a : ℕ → C → ℂ) (R : ℕ → ℝ),
        (∀ n, 0 ≤ R n) → (∀ n c, ‖a n c‖ ≤ R n) →
        Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0) →
        (∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop) →
        ∀ z : ℕ → ℂ, (∀ n, z n ∈ bulk δ) →
          ∀ (J : Type u) [Countable J] (d : C → J → ℂ)
            (B : C × J → ℕ → Set ℂ), (∀ c j, MeasurableSet (B c j)) → (∀ c j, Bornology.IsBounded (B c j)) →
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          let v n c := z n + a n c / (s n : ℂ)
          let w n (j : C × J) := v n j.1 + d j.1 j.2 / (s n : ℂ)
          ∃ P : Measure (((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))),
            P.map (fun p ↦ p.1.1) = independentPlanarPoissonSampleLaw C ∧
            (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
            (∀ n, P.map (fun p ↦ (p.2 n, cutPeriodicWrap (p.2 n))) =
              (matrixLaw (W n) (L n)).map (fun A ↦ (A, cutPeriodicWrap A))) ∧
            ∀ᵐ p ∂P, ∀ view : Bool,
              Tendsto (fun n ↦ jointScaledBandConfiguration (fun _ ↦ s n) (w n) (cutPairView (p.2 n) view))
                atTop (𝓝 (fun j ↦ PlanarVagueMeasure.translate (d j.1 j.2)
                  (PlanarPoissonSample.configuration (p.1.1 j.1)))) ∧
              ∀ (j : C × J) (m : ℕ), ∀ᶠ n in atTop,
                scaledBandWindowCount (s n) (w n j) (B j m) (cutPairView (p.2 n) view) =
                  PlanarPoissonSample.borelWindowCount (translatedWindow (d j.1 j.2) (B j m)) (p.1.1 j.1)

set_option maxHeartbeats 13500000 in
theorem bulkClusteredRingOpenBorelCountCoupling_of_separated
    (hCoupling : BulkSeparatedRingOpenBothScaleVagueOrderedBorelCountCoupling.{u})
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkClusteredRingOpenBorelCountCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz J _ d B hB hBb s v w
  obtain ⟨b, hb, hDensity⟩ := hLower δ hδ hδ'
  have hs n : s n ≠ 0 := (Real.sqrt_pos_of_pos (mul_pos
    (by exact_mod_cast Nat.mul_pos (by have := hW n; omega) (by have := hL n; omega))
    (hb.trans_le (hDensity (W n) (hW n) (z n) (hz n))))).ne'
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (J × ℕ))
  let window (c : C) : Option (J × ℕ) → Set ℂ
    | none => ∅
    | some (j, m) => translatedWindow (d c j) (B (c, j) m)
  have hM c tag : MeasurableSet (window c tag) := by
    cases tag with
    | none => exact MeasurableSet.empty
    | some jm => exact measurableSet_translatedWindow _ (hB (c, jm.1) jm.2)
  have hBb' c tag : Bornology.IsBounded (window c tag) := by
    cases tag with
    | none => exact Bornology.isBounded_empty
    | some jm =>
      obtain ⟨radius, hRadius⟩ := (hBb (c, jm.1) jm.2).subset_closedBall (0 : ℂ)
      exact isBounded_translatedWindow_of_closedBall (d c jm.1) hRadius
  obtain ⟨P, hTarget, hSource, hPair, hAS⟩ :=
    hCoupling δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz
      (fun c m ↦ window c (e m)) (fun c m ↦ hM c (e m)) (fun c m ↦ hBb' c (e m))
  refine ⟨P, hTarget, hSource, hPair, ?_⟩
  filter_upwards [hAS] with p hp view
  let H n := cutPairView (p.2 n) view
  have hV c : Tendsto (fun n ↦ jointScaledBandConfiguration (fun _ : C ↦ s n) (v n) (H n) c)
      atTop (𝓝 (PlanarPoissonSample.configuration (p.1.1 c))) :=
    tendsto_pi_nhds.mp (hp view false).1 c
  refine ⟨tendsto_pi_nhds.mpr fun j ↦ ?_, ?_⟩
  · refine ((PlanarVagueMeasure.continuous_translate_fixed (d j.1 j.2)).continuousAt.tendsto.comp
      (hV j.1)).congr fun n ↦ ?_
    exact (scaledBandConfiguration_recenter (s n) (hs n) (v n j.1) (d j.1 j.2) (H n)).symm
  intro j m
  obtain ⟨i, hi⟩ := he (some (j.2, m))
  have hCount := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp ((hp view false).2.snd_nhds) j.1) i
  change Tendsto (fun n ↦ scaledBandWindowCount (s n) (v n j.1) (window j.1 (e i)) (H n))
    atTop (𝓝 (PlanarPoissonSample.borelWindowCount (window j.1 (e i)) (p.1.1 j.1))) at hCount
  rw [hi, nhds_discrete ℕ, tendsto_pure] at hCount
  filter_upwards [hCount] with n hn
  exact (scaledBandWindowCount_recenter (s n) (hs n) (v n j.1) (d j.1 j.2) (B j m) (H n)).trans hn

end NHBandPoisson
