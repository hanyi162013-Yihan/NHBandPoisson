module

public import NHBandPoisson.SeparatedOneCutBothScaleBorelLabels
public import NHBandPoisson.SeparatedOrderedBorelCountCoupling
public import NHBandPoisson.RankedBandUnfoldingDilation
public import NHBandPoisson.BandVagueUnfoldingDilation

/-! The same wraparound-deletion coupling works for the common scale
and for unfolding with the local limiting density at each center.
Both views and both scales give the same limiting Poisson geometry. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

def locallyUnfoldedSeparatedOrderedCountGeometry {C : Type*} {W L : ℕ}
    (t : C → ℝ) (v : C → ℂ) (B : C → ℕ → Set ℂ) (x : BandMatrix W L) : SeparatedOrderedCountGeometry C :=
  (fun c ↦ rankedUnfoldedBandSpectrum (t c) (v c) x, fun c j ↦ scaledBandWindowCount (t c) (v c) (B c j) x)

theorem measurable_locallyUnfoldedSeparatedOrderedCountGeometry {C : Type*} {W L : ℕ}
    (t : C → ℝ) (v : C → ℂ) {B : C → ℕ → Set ℂ} (hB : ∀ c j, MeasurableSet (B c j)) :
    Measurable (locallyUnfoldedSeparatedOrderedCountGeometry (W := W) (L := L) t v B) :=
  (measurable_pi_iff.mpr fun c ↦ measurable_rankedUnfoldedBandSpectrum (t c) (v c)).prodMk
    (measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun j ↦ measurable_scaledBandWindowCount (t c) (v c) (hB c j))

def BulkSeparatedRingOpenBothScaleOrderedBorelCountCoupling : Prop :=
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
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          let v n c := z n + a n c / (s n : ℂ)
          let t n (native : Bool) c := if native then
            Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (v n c)) else s n
          ∃ P : Measure (((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))),
            P.map (fun p ↦ p.1.1) = independentPlanarPoissonSampleLaw C ∧
            (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
            (∀ n, P.map (fun p ↦ (p.2 n, cutPeriodicWrap (p.2 n))) =
              (matrixLaw (W n) (L n)).map (fun A ↦ (A, cutPeriodicWrap A))) ∧
            ∀ᵐ p ∂P, ∀ (b native : Bool), Tendsto
              (fun n ↦ locallyUnfoldedSeparatedOrderedCountGeometry (t n native) (v n) B (cutPairView (p.2 n) b))
              atTop (𝓝 (separatedPoissonOrderedCountGeometry B p.1.1))

def BulkSeparatedRingOpenBothScaleVagueOrderedBorelCountCoupling : Prop :=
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
              atTop (𝓝 (separatedPoissonOrderedCountGeometry B p.1.1))

set_option maxHeartbeats 11000000 in
theorem bulkSeparatedRingOpenBothScaleVagueOrderedBorelCountCoupling_of_counts
    (hCount : BulkTranslatedBorelWindowCountVariation.{u} matrixLaw)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkSeparatedRingOpenBothScaleVagueOrderedBorelCountCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz B hB hBb s v t
  obtain ⟨b, hb, hDensity⟩ := hLower δ hδ hδ'
  have hν n : 0 < bulkMeanDensityLimit (W n) (z n) := hb.trans_le (hDensity (W n) (hW n) (z n) (hz n))
  have hW₀ n : 0 < W n := by have := hW n; omega
  have hL₀ n : 0 < L n := by have := hL n; omega
  have hs n : 0 < s n := Real.sqrt_pos_of_pos
    (mul_pos (by exact_mod_cast Nat.mul_pos (hW₀ n) (hL₀ n)) (hν n))
  obtain ⟨E, hE⟩ := exists_eventual_finset_exhaustion C
  let view j := pairedCenterIndices (E j)
  let A n := BandMatrix (W n) (L n)
  let M n := matrixLaw (W n) (L n)
  let Y := C → PlanarPoissonSample.State
  let ν := independentPlanarPoissonSampleLaw C
  let X n (x : A n) (c : C × Bool) := fun j ↦
    (s n : ℂ) * (orderedEigenvalues (cutPairView x c.2) j - v n c.1)
  have hCut n := measurePreserving_cutPeriodicWrap (W n) (L n)
  have hX n c : Measurable (fun x ↦ X n x c) :=
    (measurable_unfoldedRingEigenvalues (s n) (v n c.1)).comp (measurable_cutPairView _ _ c.2)
  have hXNull n (c : C × Bool) (U : Set ℂ) (hU : MeasurableSet U) (hZero : volume U = 0) : ∀ᵐ x ∂M n, finitePointWindowCount (X n x c) U = 0 := by
    rcases c with ⟨i, b⟩
    cases b
    · exact ae_scaledRingWindowCount_eq_zero_of_null (hW₀ n) (hL₀ n) (hs n) (v n i) hU hZero
    · change ∀ᵐ x ∂M n, scaledBandWindowCount (s n) (v n i) U (cutPeriodicWrap x) = 0
      exact ae_of_ae_map (hCut n).measurable.aemeasurable
        ((hCut n).map_eq.symm ▸ ae_scaledOpenWindowCount_eq_zero_of_null (hW₀ n) (hL₀ n) (hs n) (v n i) hU hZero)
  let Count j := view j → Fin j → ℕ
  let K j := Count j × Count j
  let F₀ j n (native : Bool) (x : A n) (c : view j) (i : Fin j) :=
    scaledBandWindowCount (t n native c.val.1) (v n c.val.1) (B c.val.1 i.val) (cutPairView x c.val.2)
  let F j n (x : A n) := (F₀ j n false x, F₀ j n true x)
  let G₀ j (y : Y) (c : view j) (i : Fin j) := PlanarPoissonSample.borelWindowCount (B c.val.1 i.val) (y c.val.1)
  let G j (y : Y) := (G₀ j y, G₀ j y)
  have hF₀ j n native : Measurable (F₀ j n native) := measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun i ↦
    (measurable_scaledBandWindowCount _ _ (hB c.val.1 i.val)).comp (measurable_cutPairView _ _ c.val.2)
  have hF j n : Measurable (F j n) := (hF₀ j n false).prodMk (hF₀ j n true)
  have hG₀ j : Measurable (G₀ j) := measurable_pi_iff.mpr fun c ↦ measurable_pi_iff.mpr fun i ↦
    (PlanarPoissonSample.measurable_borelWindowCount (hB c.val.1 i.val)).comp (measurable_pi_apply c.val.1)
  have hG j : Measurable (G j) := (hG₀ j).prodMk (hG₀ j)
  obtain ⟨d, hd, P, hP, hSource, hMatch⟩ := exists_fullSequencePoissonViewsMatching_withLabels_of_diskGridCounts
    (K := K) M ν (fun y (c : C × Bool) ↦ y c.1) (fun c ↦ measurable_pi_apply c.1)
    (fun c ↦ map_independentPlanarPoissonSampleLaw_eval c.1) view X hX hXNull F G hF hG
    (fun j k m _ ε hε ↦ eventually_recenteredOneCut_gridAndBothScaleBorelLabels_variation hCount hLower
      hδ hδ' W L hW hL hN hScale a R hR hA hGrowth hSep z hz (E j) k m
      (fun c (i : Fin j) ↦ hB c.val i.val) (fun c (i : Fin j) ↦ hBb c.val i.val) hε)
  let S := (Y × ℝ) × (∀ n, A n)
  let O (p : S) := p.1.1
  have hO : MeasurePreserving O P ν := by
    refine ⟨measurable_fst.comp measurable_fst, ?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst, hP, Measure.map_fst_prod, measure_univ, one_smul]
  have hPair n : P.map (fun p ↦ (p.2 n, cutPeriodicWrap (p.2 n))) =
      (M n).map (fun x ↦ (x, cutPeriodicWrap x)) := by
    let T (x : A n) := (x, cutPeriodicWrap x)
    have hT : Measurable T := measurable_id.prodMk (hCut n).measurable
    change P.map (T ∘ fun p ↦ p.2 n) = (M n).map T
    have hEval : Measurable (fun p : S ↦ p.2 n) := (measurable_pi_apply n).comp measurable_snd
    rw [← Measure.map_map hT hEval, hSource n]
  have hGood : ∀ᵐ p ∂P, ∀ c : C,
      StrictMono (fun q ↦ ‖PlanarPoissonSample.radialSpectralPoint (O p c) q‖) ∧
      PlanarPoissonSample.atoms (O p c) = Measure.sum
        (fun q : ℕ ↦ Measure.dirac (PlanarPoissonSample.radialSpectralPoint (O p c) q)) := by
    apply ae_all_iff.mpr
    intro c
    have hState : MeasurePreserving (fun y : Y ↦ y c) ν PlanarPoissonSample.law :=
      ⟨measurable_pi_apply c, map_independentPlanarPoissonSampleLaw_eval c⟩
    exact (hState.comp hO).quasiMeasurePreserving.ae
      ((PlanarPoissonSample.ae_radialLabel_strictMono_and_range.mono fun _ h ↦ h.1).and
        PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint)
  have hk : Tendsto (fun n ↦ d n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hd
  have hr : Tendsto (fun n ↦ (1 / 2 : ℝ) ^ d n) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hd
  refine ⟨P, hO.map_eq, hSource, hPair, ?_⟩
  filter_upwards [hMatch, hGood] with p hp hGoodP b native
  have hWindowMatch (c : C) : ∀ᶠ n in atTop,
      FinitePlanarPoisson.MatchesWithin ((1 / 2 : ℝ) ^ d n)
        (FinitePlanarPoisson.windowState (ball (0 : ℂ) (d n + 1 : ℕ)) (X n (p.2 n) (c, b)))
        (PlanarPoissonSample.boundedWindowState (d n + 1) (ball (0 : ℂ) (d n + 1 : ℕ)) (O p c)) := by
    filter_upwards [hp, hd.eventually (hE c)] with n hn hc
    exact hn.2 ⟨(c, b), Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩⟩
  let r n (c : C) := Real.sqrt (bulkMeanDensityLimit (W n) (v n c) / bulkMeanDensityLimit (W n) (z n))
  have hFactor (c : C) : Tendsto (fun n ↦ r n c) atTop (𝓝 1) ∧ ∀ n, r n c * s n = t n true c :=
    tendsto_bulkUnfoldingRatio_of_growingWindow hLower hδ hδ' W L hW hL hN (fun n ↦ 2 * R n + 1)
      (fun n ↦ by linarith [hR n]) hGrowth z (fun n ↦ a n c) hz (fun n ↦ by linarith [hR n, hA n c])
  have hVague : Tendsto (fun n ↦ jointScaledBandConfiguration (fun _ ↦ s n) (v n) (cutPairView (p.2 n) b))
      atTop (𝓝 (fun c ↦ PlanarPoissonSample.configuration (O p c))) := by
    apply tendsto_pi_nhds.mpr
    intro c
    exact tendsto_configuration_of_matchesWithin_expandingBalls (fun n ↦ X n (p.2 n) (c, b)) (O p c)
      (fun n ↦ d n + 1) hk hr (hWindowMatch c)
  refine ⟨?_, ?_⟩
  · cases native
    · exact hVague
    · exact tendsto_jointScaledBandConfiguration_of_scaleFactor (fun n ↦ cutPairView (p.2 n) b) v
        (fun n _ ↦ s n) r (fun n ↦ t n true) (fun c ↦ (hFactor c).1) (fun n c ↦ (hFactor c).2 n) hVague
  have hRank (c : C) : Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (v n c) (cutPairView (p.2 n) b))
      atTop (𝓝 (PlanarPoissonSample.radialSpectralPoint (O p c))) :=
    PlanarPoissonSample.tendsto_finiteRankedReadout_of_matchesWithin_expandingBalls
      (fun n ↦ X n (p.2 n) (c, b)) (O p c) (hGoodP c).1 (hGoodP c).2 (fun n ↦ d n + 1) hk
      (fun n ↦ (1 / 2 : ℝ) ^ d n) hr (hWindowMatch c)
  refine (tendsto_pi_nhds.mpr fun c ↦ ?_).prodMk_nhds (tendsto_pi_nhds.mpr fun c ↦ ?_)
  · cases native
    · exact hRank c
    · exact tendsto_rankedUnfoldedBandSpectrum_of_scaleFactor (fun n ↦ cutPairView (p.2 n) b) (fun n ↦ v n c)
        s (fun n ↦ r n c) (fun n ↦ t n true c) (hFactor c).1 (hFactor c).2 (hRank c)
  · apply tendsto_pi_nhds.mpr
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp, hd.eventually (hE c), hd.eventually_gt_atTop j] with n hn hc hj
    let i : view (d n) := ⟨(c, b), Finset.mem_product.mpr ⟨hc, Finset.mem_univ _⟩⟩
    cases native
    · exact (congrFun (congrFun (congrArg Prod.fst hn.1) i) ⟨j, hj⟩).symm
    · exact (congrFun (congrFun (congrArg Prod.snd hn.1) i) ⟨j, hj⟩).symm

set_option maxHeartbeats 11000000 in
theorem bulkSeparatedRingOpenBothScaleOrderedBorelCountCoupling_of_counts
    (hCount : BulkTranslatedBorelWindowCountVariation.{u} matrixLaw)
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkSeparatedRingOpenBothScaleOrderedBorelCountCoupling.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz B hB hBb s v t
  obtain ⟨P, hTarget, hSource, hPair, hAS⟩ :=
    bulkSeparatedRingOpenBothScaleVagueOrderedBorelCountCoupling_of_counts hCount hLower
      δ hδ hδ' W L hW hL hN hScale C a R hR hA hGrowth hSep z hz B hB hBb
  exact ⟨P, hTarget, hSource, hPair, hAS.mono fun _ hp b native ↦ (hp b native).2⟩

end NHBandPoisson
