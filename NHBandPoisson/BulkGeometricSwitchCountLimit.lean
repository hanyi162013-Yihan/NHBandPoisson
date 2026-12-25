module

public import NHBandPoisson.BandSegmentRadialPrefix
public import NHBandPoisson.PoissonSegmentWitnessGrid
public import NHBandPoisson.FiniteSegmentWinnerCount
public import NHBandPoisson.GeometricSwitchCountStability

/-! On a positive unfolded real segment, the actual geometric
nearest-change counts of both matrix views stabilize to the Poisson
count on one common coupling. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

set_option maxHeartbeats 20000000 in
theorem exists_bandGeometricSwitchCountCoupling
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    ∃ P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))),
      P.map Prod.fst = law.prod openUnitUniform ∧
      (∀ n, P.map (fun p ↦ p.2 n) = matrixLaw (W n) (L n)) ∧
      ∀ᵐ p ∂P, ∀ᶠ n in atTop, ∀ v : Bool,
        bandSegmentWinnerCount (s n) (z n) r (cutPairView (p.2 n) v) = segmentNearestSwitchInteger 0 (r : ℂ) p.1.1 ∧
        (nearestTieTimes (bandSegmentUnfoldedPoints (s n) (z n) (cutPairView (p.2 n) v)) ∩ Ioo 0 r).ncard =
          segmentNearestSwitchInteger 0 (r : ℂ) p.1.1 := by
  intro s
  obtain ⟨P,hTarget,hSource,hAS⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  refine ⟨P,hTarget,hSource,?_⟩
  have hpAE := hτ.quasiMeasurePreserving
  filter_upwards [hAS, hpAE.ae (ae_exists_radialPrefix_witnessGrid_with_normGap hr),
    hpAE.ae (ae_segmentNearestSwitchInteger_eq_ncard_segmentNearestTieTimes hr),
    hpAE.ae (ae_distinct_radialSpectralPoint_distances 0)]
    with p hp ⟨m,hm,hTail,k,w,hWin,hWit⟩ hActual hInj
  let X := radialSpectralPoint (τ p)
  have hFar (t : ℝ) (ht : t ∈ Icc 0 r) (j : ℕ) (hj : m ≤ j) :
      dist (X 0) (t : ℂ) < dist (X j) (t : ℂ) :=
    dist_lt_of_norm_gap_on_segment ht (hTail j hj)
  let Y (i : Fin m) := X i.val
  have hY0 : Injective (fun i : Fin m ↦ dist (Y i) (0 : ℂ)) := hInj.comp Fin.val_injective
  have hM : ‖X 0‖+2*r < ‖X m‖ := hTail m le_rfl
  let t := dyadicRealSegmentCenter r k
  have ht : StrictMono t := by
    intro i j hij
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)) hr
  have ht₀ : t 0 = 0 := by simp [t,dyadicRealSegmentCenter]
  have htEnd : t (2^k) = r := by
    unfold t dyadicRealSegmentCenter
    rw [Nat.cast_pow,Nat.cast_ofNat,div_self (by positivity),one_mul]
  have hCount := ncard_segmentWinnerLabels_eq_ncard_nearestTieTimes_add_one_of_witnesses
    Y hY0 t ht (2^k) r ht₀ htEnd w hWin hWit
  have hCountTie : (nearestTieTimes Y ∩ Ioo 0 r).ncard = segmentNearestSwitchInteger 0 (r : ℂ) (τ p) := by
    rw [hActual]
    change (nearestTieTimes Y ∩ Ioo 0 r).ncard = (nearestTieTimes X ∩ Ioo 0 r).ncard
    rw [nearestTieTimes_inter_Ioo_eq_radialPrefix X m hm r hFar]
  have hDim : ∀ᶠ n in atTop, m < Fintype.card (Site (W n) (L n)) := by
    have h := hN.eventually (eventually_gt_atTop m)
    simpa only [card_site] using h
  apply eventually_all.mpr
  intro v
  let R (n j : ℕ) := rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v) j
  let Yₙ (n : ℕ) (i : Fin m) := R n i.val
  have hR (j : ℕ) : Tendsto (fun n ↦ R n j) atTop (𝓝 (X j)) := tendsto_pi_nhds.mp (hp v) j
  have hNear : Tendsto Yₙ atTop (𝓝 Y) := tendsto_pi_nhds.mpr fun i ↦ hR i.val
  have hGap : ∀ᶠ n in atTop, ‖R n 0‖+2*r < ‖R n m‖ :=
    (((hR 0).norm).add_const (2*r)).eventually_lt (hR m).norm hM
  have hStable := eventually_eq_geometricSwitchCount_of_witness_grid hNear hY0 r
    t ht (2^k) ht₀ htEnd w hWin hWit
  filter_upwards [hDim,hGap,hStable] with n hn hGap hS
  have he := bandSegment_radialPrefix (s n) (z n) r (cutPairView (p.2 n) v) m hm hn hGap
  change bandSegmentWinnerCount (s n) (z n) r (cutPairView (p.2 n) v) =
    segmentNearestSwitchInteger 0 (r : ℂ) (τ p) ∧ _
  refine ⟨?_,?_⟩
  · rw [he.1]
    change (segmentWinnerLabels (Yₙ n) r).ncard-1 = _
    rw [hS.1,hCount,Nat.add_sub_cancel,hCountTie]
  · rw [he.2]
    change (nearestTieTimes (Yₙ n) ∩ Ioo 0 r).ncard = _
    exact hS.2.trans hCountTie

theorem tendstoUniformly_bandJointGeometricSwitchCountLaw
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    let F n (A : BandMatrix (W n) (L n)) :=
      (bandSegmentWinnerCount (s n) (z n) r (cutPairView A false),
       bandSegmentWinnerCount (s n) (z n) r (cutPairView A true))
    let G (p : State) := segmentNearestSwitchInteger 0 (r : ℂ) p
    TendstoUniformly (fun n S ↦ ((matrixLaw (W n) (L n)).map (F n)).real S)
      (fun S ↦ (law.map (fun p ↦ (G p,G p))).real S) atTop := by
  intro s F G
  obtain ⟨P,hTarget,hSource,hAS⟩ := exists_bandGeometricSwitchCountCoupling hOrder hδ hδ' W L hW hL hN hScale z hz hr
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  let π (n : ℕ) (p : Ω) := p.2 n
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have thisP : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  have hπ (n : ℕ) : MeasurePreserving (π n) P (matrixLaw (W n) (L n)) :=
    ⟨(measurable_pi_apply n).comp measurable_snd,hSource n⟩
  have hF (n : ℕ) : Measurable (F n) :=
    ((measurable_bandSegmentWinnerCount (s n) (z n) r).comp (measurable_cutPairView _ _ false)).prodMk
     ((measurable_bandSegmentWinnerCount (s n) (z n) r).comp (measurable_cutPairView _ _ true))
  have hG : Measurable G := measurable_segmentNearestSwitchInteger _ _
  exact tendstoUniformly_labelLaw_of_ae_eventually_eq P _ law hπ hτ hF (hG.prodMk hG)
    (hAS.mono fun _ hp ↦ hp.mono fun _ hn ↦ Prod.ext (hn false).1 (hn true).1)

end NHBandPoisson
