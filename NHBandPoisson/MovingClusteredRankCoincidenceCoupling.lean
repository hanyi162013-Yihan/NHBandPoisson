module

public import NHBandPoisson.MovingClusteredRankMembershipCoupling
public import NHBandPoisson.RecenteredRankCoincidence

/-! The full-sequence coupling preserves coincidences of selected ranks
around different centers in a cluster within either matrix view. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

def BulkMovingClusteredRingOpenRankCoincidenceCoupling : Prop :=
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
                (∀ (j : C × J) (q m : ℕ), ∀ᶠ n in atTop,
                  rankedUnfoldedBandSpectrum (t n native j) (w n j) (cutPairView (p.2 n) view) q ∈ U j m ↔
                    PlanarPoissonSample.translatedRadialSpectralPoint (d j.1 j.2) (p.1.1 j.1) q ∈ U j m) ∧
                ∀ (c : C) (j j' : J) (q q' : ℕ), ∀ᶠ n in atTop,
                  rankedUnfoldedBandSpectrum (s n) (w n (c, j)) (cutPairView (p.2 n) view) q + e n c j =
                    rankedUnfoldedBandSpectrum (s n) (w n (c, j')) (cutPairView (p.2 n) view) q' + e n c j' ↔
                  PlanarPoissonSample.translatedRadialSpectralPoint (d c j) (p.1.1 c) q + d c j =
                    PlanarPoissonSample.translatedRadialSpectralPoint (d c j') (p.1.1 c) q' + d c j'

set_option maxHeartbeats 16000000 in
theorem bulkMovingClusteredRingOpenRankCoincidenceCoupling_of_rankMembership
    (hCoupling : BulkMovingClusteredRingOpenRankMembershipCoupling.{u})
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ b > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, b ≤ bulkMeanDensityLimit W z) :
    BulkMovingClusteredRingOpenRankCoincidenceCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz J _ d e he B hB hBb U hU s v w t
  obtain ⟨b, hb, hDensity⟩ := hLower δ hδ hδ'
  have hs n : s n ≠ 0 := (Real.sqrt_pos_of_pos (mul_pos
    (by exact_mod_cast Nat.mul_pos (by have := hW n; omega) (by have := hL n; omega))
    (hb.trans_le (hDensity (W n) (hW n) (z n) (hz n))))).ne'
  let d' (c : C) : Option J → ℂ
    | none => 0
    | some j => d c j
  let e' (n : ℕ) (c : C) : Option J → ℂ
    | none => 0
    | some j => e n c j
  have he' c j : Tendsto (fun n ↦ e' n c j) atTop (𝓝 (d' c j)) := by
    cases j with
    | none => exact tendsto_const_nhds
    | some j => exact he c j
  let B' (j : C × Option J) (m : ℕ) := j.2.elim ∅ (fun j' ↦ B (j.1, j') m)
  let U' (j : C × Option J) (m : ℕ) := j.2.elim ∅ (fun j' ↦ U (j.1, j') m)
  have hB' (j : C × Option J) m : MeasurableSet (B' j m) := by
    rcases j with ⟨c, _ | j⟩
    · exact MeasurableSet.empty
    · exact hB (c, j) m
  have hBb' (j : C × Option J) m : Bornology.IsBounded (B' j m) := by
    rcases j with ⟨c, _ | j⟩
    · exact Bornology.isBounded_empty
    · exact hBb (c, j) m
  have hU' (j : C × Option J) m : MeasurableSet (U' j m) := by
    rcases j with ⟨c, _ | j⟩
    · exact MeasurableSet.empty
    · exact hU (c, j) m
  obtain ⟨P, hTarget, hSource, hPair, hAS⟩ :=
    hCoupling δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz (Option J) d' e' he' B' hB' hBb' U' hU'
  let S := ((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let O (p : S) := p.1.1
  have hO : MeasurePreserving O P (independentPlanarPoissonSampleLaw C) :=
    ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hGood : ∀ᵐ p ∂P, ∀ c : C,
      StrictMono (fun q ↦ ‖PlanarPoissonSample.radialSpectralPoint (O p c) q‖) ∧
      PlanarPoissonSample.atoms (O p c) = Measure.sum (fun q ↦ Measure.dirac (PlanarPoissonSample.radialSpectralPoint (O p c) q)) := by
    apply ae_all_iff.mpr
    intro c
    have hState : MeasurePreserving (fun x : C → PlanarPoissonSample.State ↦ x c)
        (independentPlanarPoissonSampleLaw C) PlanarPoissonSample.law :=
      ⟨measurable_pi_apply c, map_independentPlanarPoissonSampleLaw_eval c⟩
    exact (hState.comp hO).quasiMeasurePreserving.ae ((PlanarPoissonSample.ae_radialLabel_strictMono_and_range.mono
      fun _ hx ↦ hx.1).and PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint)
  refine ⟨P, hTarget, hSource, hPair, ?_⟩
  filter_upwards [hAS, hGood] with p hp hGoodP view native
  refine ⟨tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mp (hp view native).1 (j.1, some j.2),
    tendsto_pi_nhds.mpr fun j ↦ tendsto_pi_nhds.mp (hp view native).2.1 (j.1, some j.2),
    fun j m ↦ (hp view native).2.2.1 (j.1, some j.2) m,
    fun j q m ↦ (hp view native).2.2.2 (j.1, some j.2) q m, ?_⟩
  intro c j j' q q'
  let A n := cutPairView (p.2 n) view
  let D := PlanarPoissonSample.configuration (O p c)
  have hZero : PlanarVagueMeasure.translate 0 D = D := by
    apply PlanarVagueMeasure.ext_measure
    change D.measure.map (fun z : ℂ ↦ z - 0) = _
    simp
  have hV := tendsto_pi_nhds.mp (hp view false).1 (c, none)
  have hV' : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite
      (fun i ↦ (s n : ℂ) * (orderedEigenvalues (A n) i - v n c))) atTop (𝓝 D) := by
    simpa only [jointScaledBandConfiguration, d', e', zero_div, add_zero,
      Bool.false_eq_true, ite_false, O, D, hZero, A] using hV
  have hE := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hp view false).2.1 (c, some j)) q
  have hF := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hp view false).2.1 (c, some j')) q'
  exact eventually_rankedRecenteredBandSelections_eq_iff A hs (fun n ↦ v n c)
    (fun n ↦ e n c j) (fun n ↦ e n c j') (he c j) (he c j') hN (O p c) q q'
    (hGoodP c).1 (hGoodP c).2 hV' hE hF

end NHBandPoisson
