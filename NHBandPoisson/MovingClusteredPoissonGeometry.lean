module

public import NHBandPoisson.RecenteredMovingWindowCountAgreement
public import NHBandPoisson.BandVagueUnfoldingDilation
public import NHBandPoisson.CountableLabelDisagreementWeakLimit
public import NHBandPoisson.SeparatedWholeSpectrumLimit

/-! The offsets may move to their limits inside each cluster. At both
unfolding scales, every view converges to the appropriate translation
of its cluster's Poisson configuration and bounded Borel counts. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

abbrev ClusteredSpectralView (C J : Type*) := (Bool × Bool) × (C × J)

abbrev RingOpenClusteredSpectralGeometry (C J : Type*) :=
  (ClusteredSpectralView C J → PlanarVagueMeasure) × ((ClusteredSpectralView C J × ℕ) → ℕ)

def ringOpenClusteredSpectralGeometry {C J : Type*} {W L : ℕ}
    (t : Bool → C × J → ℝ) (w : C × J → ℂ) (B : C × J → ℕ → Set ℂ) (x : BandMatrix W L) :
    RingOpenClusteredSpectralGeometry C J :=
  (fun j ↦ jointScaledBandConfiguration (t j.1.2) w (cutPairView x j.1.1) j.2,
    fun j ↦ scaledBandWindowCount (t j.1.1.2 j.1.2) (w j.1.2) (B j.1.2 j.2) (cutPairView x j.1.1.1))

set_option maxHeartbeats 3200000 in
theorem measurable_ringOpenClusteredSpectralGeometry {C J : Type*} {W L : ℕ}
    (t : Bool → C × J → ℝ) (w : C × J → ℂ) {B : C × J → ℕ → Set ℂ}
    (hB : ∀ j m, MeasurableSet (B j m)) :
    Measurable (ringOpenClusteredSpectralGeometry (W := W) (L := L) t w B) := by
  unfold ringOpenClusteredSpectralGeometry
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro j
    change Measurable (fun x : BandMatrix W L ↦ jointScaledBandConfiguration (t j.1.2) w (cutPairView x j.1.1) j.2)
    exact (measurable_pi_apply j.2).comp
      ((measurable_jointScaledBandConfiguration (t j.1.2) w).comp (measurable_cutPairView W L j.1.1))
  · apply measurable_pi_iff.mpr
    intro j
    exact (measurable_scaledBandWindowCount (t j.1.1.2 j.1.2) (w j.1.2) (hB j.1.2 j.2)).comp
      (measurable_cutPairView W L j.1.1.1)

def ringOpenClusteredPoissonSpectralGeometry {C J : Type*} (d : C → J → ℂ) (B : C × J → ℕ → Set ℂ)
    (x : C → PlanarPoissonSample.State) : RingOpenClusteredSpectralGeometry C J :=
  (fun j ↦ PlanarVagueMeasure.translate (d j.2.1 j.2.2) (PlanarPoissonSample.configuration (x j.2.1)),
    fun j ↦ PlanarPoissonSample.borelWindowCount (translatedWindow (d j.1.2.1 j.1.2.2) (B j.1.2 j.2)) (x j.1.2.1))

set_option maxHeartbeats 3200000 in
theorem measurable_ringOpenClusteredPoissonSpectralGeometry {C J : Type*} (d : C → J → ℂ)
    {B : C × J → ℕ → Set ℂ} (hB : ∀ j m, MeasurableSet (B j m)) :
    Measurable (ringOpenClusteredPoissonSpectralGeometry d B) := by
  unfold ringOpenClusteredPoissonSpectralGeometry
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro j
    exact (PlanarVagueMeasure.continuous_translate_fixed (d j.2.1 j.2.2)).measurable.comp
      (PlanarPoissonSample.continuous_configuration.measurable.comp (measurable_pi_apply j.2.1))
  · apply measurable_pi_iff.mpr
    intro j
    exact (PlanarPoissonSample.measurable_borelWindowCount
      (measurableSet_translatedWindow (d j.1.2.1 j.1.2.2) (hB j.1.2 j.2))).comp (measurable_pi_apply j.1.2.1)

def BulkMovingClusteredRingOpenSpectralGeometryLaw : Prop :=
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
            let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
            let v n c := z n + a n c / (s n : ℂ)
            let w n (j : C × J) := v n j.1 + e n j.1 j.2 / (s n : ℂ)
            let t n (native : Bool) (j : C × J) := if native then
              Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (w n j)) else s n
            Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
              (measurable_ringOpenClusteredSpectralGeometry (t n) (w n) hB)) atTop
              (𝓝 (observationLaw (independentPlanarPoissonSampleLaw C)
                (measurable_ringOpenClusteredPoissonSpectralGeometry d hB)))

set_option maxHeartbeats 24000000 in
theorem bulkMovingClusteredRingOpenSpectralGeometryLaw_of_fixed
    (hCoupling : BulkClusteredRingOpenBorelCountCoupling.{u})
    (hLower : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) :
    BulkMovingClusteredRingOpenSpectralGeometryLaw.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale C _ a R hR hA hGrowth hSep z hz J _ d e he B hB hBb s v w t
  obtain ⟨c₀, hc₀, hDensity⟩ := hLower δ hδ hδ'
  have hs n : 0 < s n := Real.sqrt_pos_of_pos (mul_pos
    (by exact_mod_cast Nat.mul_pos (by have := hW n; omega) (by have := hL n; omega))
    (hc₀.trans_le (hDensity (W n) (hW n) (z n) (hz n))))
  let v₀ n (j : C × J) := v n j.1 + d j.1 j.2 / (s n : ℂ)
  let offset (n : ℕ) (j : C × J) := e n j.1 j.2 - d j.1 j.2
  have hOff (j : C × J) : Tendsto (fun n ↦ offset n j) atTop (𝓝 0) := by
    simpa only [offset, sub_self] using (he j.1 j.2).sub_const (d j.1 j.2)
  have hw₀ n (j : C × J) : w n j = v₀ n j + offset n j / (s n : ℂ) := by
    unfold w v₀ offset
    rw [sub_div]
    abel
  have hw n (j : C × J) : w n j = z n + (a n j.1 + e n j.1 j.2) / (s n : ℂ) := by
    unfold w v
    rw [add_div, add_assoc]
  have hv₀ n (j : C × J) : v₀ n j = z n + (a n j.1 + d j.1 j.2) / (s n : ℂ) := by
    unfold v₀ v
    rw [add_div, add_assoc]
  have hK (j : C × J) : ∃ K > (0 : ℝ), ‖d j.1 j.2‖ ≤ K ∧ ∀ n, ‖e n j.1 j.2‖ ≤ K := by
    have h := (he j.1 j.2).isCompact_insert_range.isBounded
    obtain ⟨K, hK, hSub⟩ := h.subset_ball_lt 0 (0 : ℂ)
    refine ⟨K, hK, ?_, ?_⟩
    · have hMem : d j.1 j.2 ∈ ball (0 : ℂ) K := hSub (mem_insert _ _)
      rw [mem_ball, dist_zero_right] at hMem
      exact hMem.le
    · intro n
      have hMem : e n j.1 j.2 ∈ ball (0 : ℂ) K :=
        hSub (mem_insert_of_mem _ (mem_range_self n))
      rw [mem_ball, dist_zero_right] at hMem
      exact hMem.le
  choose K hK₀ hKd hKe using hK
  let R' n (j : C × J) := R n + K j
  have hR' n j : 0 ≤ R' n j := add_nonneg (hR n) (hK₀ j).le
  have hA' n (j : C × J) : ‖a n j.1 + e n j.1 j.2‖ ≤ R' n j :=
    (norm_add_le _ _).trans (add_le_add (hA n j.1) (hKe j n))
  have hD' n (j : C × J) : ‖a n j.1 + d j.1 j.2‖ ≤ R' n j :=
    (norm_add_le _ _).trans (add_le_add (hA n j.1) (hKd j))
  have hGrowth' j : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R' n j + 1))
      atTop (𝓝 0) := by
    have h := tendsto_poissonObservationErrorScale_add_const W (fun n ↦ W n * L n) (fun n ↦ 2 * R n + 1)
      (fun n ↦ by linarith [hR n]) hGrowth (A := 2 * K j) (mul_nonneg (by norm_num) (hK₀ j).le)
    convert h using 1
    funext n
    congr 1
    unfold R'
    ring
  let r n (j : C × J) := Real.sqrt (bulkMeanDensityLimit (W n) (w n j) / bulkMeanDensityLimit (W n) (z n))
  have hFactor j : Tendsto (fun n ↦ r n j) atTop (𝓝 1) ∧ ∀ n, r n j * s n = t n true j := by
    have h := tendsto_bulkUnfoldingRatio_of_growingWindow hLower hδ hδ' W L hW hL hN
      (fun n ↦ 2 * R' n j + 1) (fun n ↦ by linarith [hR' n j]) (hGrowth' j)
      z (fun n ↦ a n j.1 + e n j.1 j.2) hz (fun n ↦ by linarith [hR' n j, hA' n j])
    simpa only [r, hw, t, ite_true] using h
  obtain ⟨P, hTarget, hSource, _, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale
    C a R hR hA hGrowth hSep z hz J d B hB hBb
  let M n := matrixLaw (W n) (L n)
  let Y := C → PlanarPoissonSample.State
  let S := (Y × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : S) := p.2 n
  let τ (p : S) := p.1.1
  have hπ n : MeasurePreserving (π n) P (M n) := ⟨(measurable_pi_apply n).comp measurable_snd, hSource n⟩
  have hτ : MeasurePreserving τ P (independentPlanarPoissonSampleLaw C) :=
    ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let F n (p : S) := ringOpenClusteredSpectralGeometry (t n) (w n) B (π n p)
  let G (p : S) := ringOpenClusteredPoissonSpectralGeometry d B (τ p)
  have hF n : Measurable (F n) := (measurable_ringOpenClusteredSpectralGeometry (t n) (w n) hB).comp (hπ n).measurable
  have hG : Measurable G := (measurable_ringOpenClusteredPoissonSpectralGeometry d hB).comp hτ.measurable
  have hVague : ∀ᵐ p ∂P, Tendsto (fun n ↦ (F n p).1) atTop (𝓝 (G p).1) := by
    filter_upwards [hAS] with p hp
    apply tendsto_pi_nhds.mpr
    intro j
    let A n := cutPairView (π n p) j.1.1
    let x n (i : Fin (Fintype.card (Site (W n) (L n)))) :=
      (s n : ℂ) * (orderedEigenvalues (A n) i - w n j.2)
    let D := PlanarVagueMeasure.translate (d j.2.1 j.2.2) (PlanarPoissonSample.configuration (τ p j.2.1))
    have hFixed : Tendsto (fun n ↦ jointScaledBandConfiguration (fun _ : C × J ↦ s n) (v₀ n) (A n) j.2)
        atTop (𝓝 D) := tendsto_pi_nhds.mp (hp j.1.1).1 j.2
    have hTrans := PlanarVagueMeasure.tendsto_translate (hOff j.2) hFixed
    have hZero : PlanarVagueMeasure.translate 0 D = D := by
      apply PlanarVagueMeasure.ext_measure
      change D.measure.map (fun z : ℂ ↦ z - 0) = _
      simp
    rw [hZero] at hTrans
    have hMove : Tendsto (fun n ↦ PlanarVagueMeasure.ofFinite (x n)) atTop (𝓝 D) := by
      refine hTrans.congr fun n ↦ ?_
      change _ = PlanarVagueMeasure.ofFinite (fun i ↦ (s n : ℂ) * (orderedEigenvalues (A n) i - w n j.2))
      rw [hw₀]
      exact (scaledBandConfiguration_recenter (s n) (hs n).ne' (v₀ n j.2) (offset n j.2) (A n)).symm
    by_cases hNative : j.1.2 = true
    · refine (PlanarVagueMeasure.tendsto_ofFinite_dilation_of_tendsto x hMove (hFactor j.2).1).congr fun n ↦ ?_
      change PlanarVagueMeasure.ofFinite (fun i ↦ (r n j.2 : ℂ) * x n i) =
        PlanarVagueMeasure.ofFinite (fun i ↦ (t n j.1.2 j.2 : ℂ) * (orderedEigenvalues (A n) i - w n j.2))
      congr 1
      funext i
      unfold x
      rw [← mul_assoc, ← Complex.ofReal_mul, (hFactor j.2).2, hNative]
    · have hn : j.1.2 = false := Bool.eq_false_of_not_eq_true hNative
      simpa only [F, ringOpenClusteredSpectralGeometry, G, ringOpenClusteredPoissonSpectralGeometry,
        jointScaledBandConfiguration, t, hn, Bool.false_eq_true, ite_false, x, A, D] using hMove
  let fixedCount n (p : S) (j : ClusteredSpectralView C J × ℕ) :=
    scaledBandWindowCount (s n) (v₀ n j.1.2) (B j.1.2 j.2) (cutPairView (π n p) j.1.1.1)
  have hFixedMeas n (j : ClusteredSpectralView C J × ℕ) : Measurable (fun p ↦ fixedCount n p j) :=
    (measurable_scaledBandWindowCount _ _ (hB j.1.2 j.2)).comp
      ((measurable_cutPairView _ _ j.1.1.1).comp (hπ n).measurable)
  have hTargetBad (j : ClusteredSpectralView C J × ℕ) :
      Tendsto (fun n ↦ P.real {p | fixedCount n p j ≠ (G p).2 j}) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem P
    · intro n
      exact (measurableSet_eq_fun (hFixedMeas n j)
        ((measurable_pi_apply j).comp (measurable_snd.comp hG))).compl
    · filter_upwards [hAS] with p hp
      exact (hp j.1.1.1).2 j.1.2 j.2 |>.mono fun _ h ↦ not_not.mpr h
  let ACount n (x : BandMatrix (W n) (L n)) (j : ClusteredSpectralView C J × ℕ) :=
    scaledBandWindowCount (t n j.1.1.2 j.1.2) (w n j.1.2) (B j.1.2 j.2) (cutPairView x j.1.1.1)
  let AFixed n (x : BandMatrix (W n) (L n)) (j : ClusteredSpectralView C J × ℕ) :=
    scaledBandWindowCount (s n) (v₀ n j.1.2) (B j.1.2 j.2) (cutPairView x j.1.1.1)
  let ACommon n (x : BandMatrix (W n) (L n)) (j : ClusteredSpectralView C J × ℕ) :=
    scaledBandWindowCount (s n) (w n j.1.2) (B j.1.2 j.2) (cutPairView x j.1.1.1)
  have hBadMatrix (j : ClusteredSpectralView C J × ℕ) :
      Tendsto (fun n ↦ (M n).real {x | ACount n x j ≠ AFixed n x j}) atTop (𝓝 0) := by
    have hMoving := tendsto_cutPairRecenteredMovingCountDisagreement_zero hLower hδ hδ' W L hW hL hN hScale
      (fun n ↦ a n j.1.2.1 + d j.1.2.1 j.1.2.2) (fun n ↦ R' n j.1.2) (fun n ↦ hR' n j.1.2)
      (fun n ↦ hD' n j.1.2) (hGrowth' j.1.2) z hz (hOff j.1.2) (hB j.1.2 j.2) (hBb j.1.2 j.2) j.1.1.1
    have hCommon : Tendsto (fun n ↦ (M n).real {x | AFixed n x j ≠ ACommon n x j}) atTop (𝓝 0) := by
      simpa only [AFixed, ACommon, M, hv₀, hw₀] using hMoving
    have hScaleBad : Tendsto (fun n ↦ (M n).real {x | ACommon n x j ≠ ACount n x j}) atTop (𝓝 0) := by
      by_cases hn : j.1.1.2 = true
      · have hNative := tendsto_cutPairRecenteredNativeCountDisagreement_zero hLower hδ hδ' W L hW hL hN hScale
          (fun n ↦ a n j.1.2.1 + e n j.1.2.1 j.1.2.2) (fun n ↦ R' n j.1.2) (fun n ↦ hR' n j.1.2)
          (fun n ↦ hA' n j.1.2) (hGrowth' j.1.2) z hz (hB j.1.2 j.2) (hBb j.1.2 j.2) j.1.1.1
        simpa only [ACommon, ACount, M, hw, t, hn, ite_true] using hNative
      · have hn' : j.1.1.2 = false := Bool.eq_false_of_not_eq_true hn
        simp only [ACommon, ACount, t, hn', Bool.false_eq_true, ite_false, ne_eq, not_true_eq_false,
          Set.ofPred_false, measureReal_empty]
        exact tendsto_const_nhds
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [add_zero] using hCommon.add hScaleBad)
    have hSub : {x | ACount n x j ≠ AFixed n x j} ⊆
        {x | AFixed n x j ≠ ACommon n x j} ∪ {x | ACommon n x j ≠ ACount n x j} := by
      intro x hx
      by_cases h : AFixed n x j = ACommon n x j
      · exact Or.inr (fun he ↦ hx (h.trans he).symm)
      · exact Or.inl h
    exact (measureReal_mono hSub).trans (measureReal_union_le _ _)
  have hMismatch (j : ClusteredSpectralView C J × ℕ) :
      Tendsto (fun n ↦ P.real {p | (F n p).2 j ≠ (G p).2 j}) atTop (𝓝 0) := by
    have hBadMeas (n : ℕ) : MeasurableSet {x | ACount n x j ≠ AFixed n x j} :=
      (measurableSet_eq_fun ((measurable_scaledBandWindowCount _ _ (hB _ _)).comp (measurable_cutPairView _ _ _))
        ((measurable_scaledBandWindowCount _ _ (hB _ _)).comp (measurable_cutPairView _ _ _))).compl
    have hLaw (n : ℕ) :
        P.real {p | (F n p).2 j ≠ fixedCount n p j} = (M n).real {x | ACount n x j ≠ AFixed n x j} := by
      change P.real (π n ⁻¹' {x | ACount n x j ≠ AFixed n x j}) = _
      rw [← map_measureReal_apply (hπ n).measurable (hBadMeas n), (hπ n).map_eq]
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (by simpa only [add_zero] using (hBadMatrix j).add (hTargetBad j))
    rw [← hLaw n]
    have hSub : {p | (F n p).2 j ≠ (G p).2 j} ⊆
        {p | (F n p).2 j ≠ fixedCount n p j} ∪ {p | fixedCount n p j ≠ (G p).2 j} := by
      intro p hp
      by_cases h : (F n p).2 j = fixedCount n p j
      · exact Or.inr (fun he ↦ hp (h.trans he))
      · exact Or.inl h
    exact (measureReal_mono hSub).trans (measureReal_union_le _ _)
  have hWeak := tendsto_observationLaw_of_ae_first_and_countableLabelDisagreement P
    (fun n ↦ measurable_fst.comp (hF n)) (measurable_fst.comp hG)
    (fun n ↦ measurable_snd.comp (hF n)) (measurable_snd.comp hG) hVague hMismatch
  have hRight : observationLaw P hG = observationLaw (independentPlanarPoissonSampleLaw C)
      (measurable_ringOpenClusteredPoissonSpectralGeometry d hB) := by
    apply ProbabilityMeasure.toMeasure_injective
    change P.map (ringOpenClusteredPoissonSpectralGeometry d B ∘ τ) = _
    rw [← Measure.map_map (measurable_ringOpenClusteredPoissonSpectralGeometry d hB) hτ.measurable, hτ.map_eq]
    rfl
  change Tendsto (fun n ↦ observationLaw P (hF n)) atTop (𝓝 (observationLaw P hG)) at hWeak
  rw [hRight] at hWeak
  refine hWeak.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change P.map (ringOpenClusteredSpectralGeometry (t n) (w n) B ∘ π n) = _
  rw [← Measure.map_map (measurable_ringOpenClusteredSpectralGeometry (t n) (w n) hB) (hπ n).measurable,
    (hπ n).map_eq]
  rfl

end NHBandPoisson
