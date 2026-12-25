module

public import NHBandPoisson.OpenActualCutMargin
public import NHBandPoisson.BoxIntervalPinnedWeightLocality

/-! Locality at a pin separated from the actual cut bonds of an
ordinary open-chain restriction. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ r : ℕ}

theorem openInterval_no_cut_at_pin_of_pos (s : ℕ) (hr : s+r≤ℓ)
    (a : Site W r) (h : 0<openIntervalCutMargin ℓ s a.1)
    (v : RestrictionExterior (boxIntervalSiteEmbedding W s hr)) :
    ¬OpenAdjacent (boxIntervalSiteEmbedding W s hr a).1 v.val.1 := by
  intro hv
  have hL := openIntervalCutMargin_le_crossing s hr a a v hv
  rw [openBlockDistance_self] at hL
  exact (not_le_of_gt h) hL

theorem lintegral_openIntervalPinnedCandidateDifference_le_actualCuts (hW : 0<W) (z : ℂ) (s : ℕ) (hr : s+r≤ℓ)
    (a x : Site W r) (ha : 0<openIntervalCutMargin ℓ s a.1)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (openMatrixLaw W ℓ) openBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    (∫⁻ A, scalarSquarePower (q/6) (boxIntervalPinnedCandidateDifference (boxIntervalSiteEmbedding W s hr) z a x A)
      ∂openMatrixLaw W ℓ) ≤
      ENNReal.ofReal (72*(max 1 C)^2*(W:ℝ)^81*Real.exp (-(c/6)*(openIntervalCutMargin ℓ s a.1-1:ℕ)/W)) := by
  let e := boxIntervalSiteEmbedding W s hr
  let D := openIntervalCutMargin ℓ s a.1-1
  have hNoCut (v : RestrictionExterior e) : ¬OpenAdjacent (e a).1 v.val.1 := openInterval_no_cut_at_pin_of_pos s hr a ha v
  have h := lintegral_boxIntervalPinnedCandidateDifference_le OpenAdjacent
    (fun {_ _} h ↦ openAdjacent_comm.mp h) hW z e a x
    (fun y ↦ openAdjacent_boxInterval_iff s hr a.1 y.1) hNoCut
    (show 0<q/3 by positivity) (by linarith : q/3≤1)
    (one_le_minorDifferencePrefactor hW C) (ae_openMatrixLaw_supported W ℓ)
    (t := -(c/3)*(D:ℝ)/W) (by
      intro x' _ y hy
      change (∫⁻ A, scalarSquarePower (q/3) (boxIntervalMinorGreenDifference e z a x' y A)
        ∂openMatrixLaw W ℓ) ≤ _
      rw [lintegral_boxIntervalMinorGreenDifference_swap _ (openMatrixLaw_map_transpose W ℓ)]
      exact lintegral_openIntervalMinorGreenDifference_le hW z s hr a y x' D hq hq' hC hc hSub hFull
        (fun u v hu ↦ openIntervalCutMargin_sub_one_le_neighbor_crossing s hr a y.val u v (Finset.mem_filter.mp hy).2 hu))
  rw [show q/3/2=q/6 by ring] at h
  refine h.trans_eq ?_
  congr 1
  rw [show (-(c/3)*(D:ℝ)/W)/2 = -(c/6)*D/W by ring]
  change _ = 72*(max 1 C)^2*(W:ℝ)^81*Real.exp (-(c/6)*D/W)
  ring

theorem lintegral_openIntervalGaussianPinnedLeftDifference_le_actualCuts (hW : 0<W)
    (z : ℂ) (hz : ‖z‖≤1) (s : ℕ) (hr : s+r≤ℓ) (a : Site W r) (x : DeletedSite a)
    (ha : 0<openIntervalCutMargin ℓ s a.1)
    {q C c : ℝ} (hq : 0<q) (hq' : q≤1) (hC : 0<C) (hc : 0≤c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (openMatrixLaw W ℓ) openBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    let e := boxIntervalSiteEmbedding W s hr
    (∫⁻ p, scalarSquarePower (q/12)
      (boxIntervalGaussianPinnedLeftDifference OpenAdjacent e a
        (fun y ↦ openAdjacent_boxInterval_iff s hr a.1 y.1)
        (openInterval_no_cut_at_pin_of_pos s hr a ha)
        z x.val p.1 p.2)
      ∂(openMatrixLaw W ℓ).prod (Measure.pi (fun _ : AdjacentRowColumns OpenAdjacent (e a) ↦ entryLaw W)))≤
      ENNReal.ofReal (31500*(max 1 C)^3*(W:ℝ)^122*Real.exp (-(c/12)*(openIntervalCutMargin ℓ s a.1-1:ℕ)/W)) := by
  dsimp only
  refine lintegral_leftDifference_le_of_minorMoments OpenAdjacent _ hW _ a x _ _ z hz hq hq' hC hc
    openBlockDistance hFull _ (fun y _ ↦ lintegral_openIntervalPinnedCandidateDifference_le_actualCuts
      hW z s hr a y ha hq hq' hC hc hSub hFull) ?_
  intro y hy
  exact lintegral_openIntervalMinorGreenDifference_le hW z s hr a y x _ hq hq' hC hc hSub hFull
    (fun u v hu ↦ openIntervalCutMargin_sub_one_le_neighbor_crossing s hr a y.val u v (Finset.mem_filter.mp hy).2 hu)

theorem lintegral_openIntervalGaussianPinnedTraceWeight_sub_le_actualCuts (hW : 0<W) (z : ℂ) (hz : ‖z‖≤1)
    (s : ℕ) (hr : s+r≤ℓ) (a : Site W r) (ha : 0<openIntervalCutMargin ℓ s a.1)
    (k : ℕ) (hk : 1≤k) (hk' : k≤2) {q C c : ℝ}
    (hq : 0<q) (hq' : q≤1/2) (hC : 0<C) (hc : 0<c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (openMatrixLaw W ℓ) openBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    let e := boxIntervalSiteEmbedding W s hr
    let f := gaussianPinnedSampleRestrict OpenAdjacent e a (fun y ↦ openAdjacent_boxInterval_iff s hr a.1 y.1)
      (openInterval_no_cut_at_pin_of_pos s hr a ha)
    (∫⁻ p, ENNReal.ofReal |gaussianPinnedTraceWeight OpenAdjacent p.1 z (e a) p.2 k-
      gaussianPinnedTraceWeight OpenAdjacent (f p).1 z a (f p).2 k|
        ∂gaussianPinnedSampleLaw OpenAdjacent (e a) (openMatrixLaw W ℓ))≤
      ENNReal.ofReal (pinnedWeightLocalityPrefactor W k C c*
        Real.exp (-(((c/12)/W)*(openIntervalCutMargin ℓ s a.1-1:ℕ))/16)) := by
  let e := boxIntervalSiteEmbedding W s hr
  let D := openIntervalCutMargin ℓ s a.1-1
  let P := pinnedVectorPrefactor W C c
  let t := (c/12)/W
  let K := pinnedWeightDecaySumBound W t
  let d (x : Site W ℓ) := openBlockDistance (e a).1 x.1
  let d' (x : Site W r) := openBlockDistance a.1 x.1
  have hAdj (x y : Site W r) : OpenAdjacent (e x).1 (e y).1 ↔ OpenAdjacent x.1 y.1 :=
    openAdjacent_boxInterval_iff s hr x.1 y.1
  have hNoCut (v : RestrictionExterior e) : ¬OpenAdjacent (e a).1 v.val.1 := openInterval_no_cut_at_pin_of_pos s hr a ha v
  have hMap : MeasurePreserving (fun A : BandMatrix W ℓ ↦ A.submatrix e e)
      (openMatrixLaw W ℓ) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,openMatrixLaw_map_boxInterval W s hr⟩
  have hCard : Fintype.card (AdjacentRowColumns OpenAdjacent (e a))≤4*W := by
    have h := card_boxRowColumns_le_of_neighbors OpenAdjacent (e a) (card_open_minorBlockNeighbors_le_two _)
    change Fintype.card (AdjacentRowColumns OpenAdjacent (e a))≤3*W+1 at h
    omega
  have ht : 0<t := by unfold t; positivity
  have hSum : (∑ x : Site W ℓ, Real.exp (-(t/8)*(d x : ℝ)))≤K :=
    sum_site_decay_le_of_block_decay (openBlockDistance (e a).1) (t/8) _
      ((sum_openBlockDecay_le (e a).1 (show 0<t/8 by positivity)).trans (min_le_right ..))
  have hDist (y : Site W r) : d (e y)≤d' y := le_of_eq (openBlockDistance_boxInterval_eq s hr a y)
  have hExt (x : Site W ℓ) (hx : x∉Set.range e) : D≤d x := by
    have h := openIntervalCutMargin_lt_exterior s hr a x hx
    exact (Nat.sub_le ..).trans h.le
  have hRate (b : ℕ) : -(c/12)*(b:ℝ)/W= -t*b := by unfold t; ring
  have hD := lintegral_gaussianPinnedIntervalVectors_sub_le OpenAdjacent (openMatrixLaw W ℓ) hW e a
    (hAdj a) hNoCut z hq hc.le D
    (fun x ↦ lintegral_openIntervalGaussianPinnedLeftDifference_le_actualCuts hW z hz s hr a x ha hq (by linarith) hC hc.le hSub hFull)
    (fun x ↦ lintegral_openIntervalPinnedCandidateDifference_le_actualCuts hW z s hr a x ha hq (by linarith) hC hc.le hSub hFull)
  exact lintegral_gaussianPinnedTraceWeight_interval_sub_le_of_moments OpenAdjacent
    (openMatrixLaw W ℓ) (openMatrixLaw W r) hW e a hAdj hNoCut hMap hCard
    z hz k hk hk' (show 0<q/12 by positivity) (by linarith) P t K
    (one_le_pinnedVectorPrefactor hW C hc.le) ht.le (one_le_pinnedWeightDecaySumBound hW ht)
    d d' D hDist hExt hSum
    (fun x ↦ by
      simpa only [hRate,P,d,gaussianPinnedSampleLeft,gaussianPinnedSampleRight,gaussianPinnedSampleLaw] using
        lintegral_openGaussianPinnedVectors_spatial_le hW z hz (e a) x hq hq' hc hFull)
    (fun y ↦ by
      simpa only [hRate,P,d',gaussianPinnedSampleLeft,gaussianPinnedSampleRight,gaussianPinnedSampleLaw] using
        lintegral_openGaussianPinnedVectors_spatial_le hW z hz a y hq hq' hc hSub)
    hD

end NHBandPoisson
