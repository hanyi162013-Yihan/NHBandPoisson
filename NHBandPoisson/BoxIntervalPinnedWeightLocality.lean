module

public import NHBandPoisson.GaussianIntervalTraceComparison
public import NHBandPoisson.GaussianIntervalPinnedVectorBounds
public import NHBandPoisson.BoxIntervalTailGeometry

/-! Locality of both pinned weights for an interior pin of a block
interval in an open or periodic Gaussian box. -/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

variable {W ℓ r m : ℕ}

noncomputable def pinnedWeightDecaySumBound (W : ℕ) (t : ℝ) : ℝ :=
  (W:ℝ)*(2*(1+(t/8)⁻¹))

theorem one_le_pinnedWeightDecaySumBound (hW : 0<W) {t : ℝ} (ht : 0<t) :
    1≤pinnedWeightDecaySumBound W t := by
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have ht' : 2≤2*(1+(t/8)⁻¹) := by
    have h : 0≤(t/8)⁻¹ := by positivity
    linarith
  exact (by norm_num : (1:ℝ)≤1*2).trans (mul_le_mul hw ht' (by norm_num) (by positivity))

noncomputable def pinnedWeightLocalityPrefactor (W k : ℕ) (C c : ℝ) : ℝ :=
  let P := pinnedVectorPrefactor W C c
  let K := pinnedWeightDecaySumBound W ((c/12)/W)
  (3*(W:ℝ))^k*(144*(W:ℝ)^3*P+512*P^4*K^4)*(P*K^8)

theorem lintegral_openIntervalGaussianPinnedTraceWeight_sub_le (hW : 0<W) (z : ℂ) (hz : ‖z‖≤1)
    (s : ℕ) (hr : s+r≤ℓ) (a : Site W r) (ha : 0<blockDistanceToIntervalEnds a.1)
    (k : ℕ) (hk : 1≤k) (hk' : k≤2) {q C c : ℝ}
    (hq : 0<q) (hq' : q≤1/2) (hC : 0<C) (hc : 0<c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (openMatrixLaw W ℓ) openBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    let e := boxIntervalSiteEmbedding W s hr
    let f := gaussianPinnedSampleRestrict OpenAdjacent e a (fun y ↦ openAdjacent_boxInterval_iff s hr a.1 y.1)
      (fun v hv ↦ interior_not_intervalBoundary ha (openAdjacent_intervalExterior_boundary s hr a v hv))
    (∫⁻ p, ENNReal.ofReal |gaussianPinnedTraceWeight OpenAdjacent p.1 z (e a) p.2 k-
      gaussianPinnedTraceWeight OpenAdjacent (f p).1 z a (f p).2 k|
        ∂gaussianPinnedSampleLaw OpenAdjacent (e a) (openMatrixLaw W ℓ))≤
      ENNReal.ofReal (pinnedWeightLocalityPrefactor W k C c*
        Real.exp (-(((c/12)/W)*(blockDistanceToIntervalEnds a.1-1:ℕ))/16)) := by
  let e := boxIntervalSiteEmbedding W s hr
  let D := blockDistanceToIntervalEnds a.1-1
  let P := pinnedVectorPrefactor W C c
  let t := (c/12)/W
  let K := pinnedWeightDecaySumBound W t
  let d (x : Site W ℓ) := openBlockDistance (e a).1 x.1
  let d' (x : Site W r) := openBlockDistance a.1 x.1
  have hAdj (x y : Site W r) : OpenAdjacent (e x).1 (e y).1 ↔ OpenAdjacent x.1 y.1 :=
    openAdjacent_boxInterval_iff s hr x.1 y.1
  have hNoCut (v : RestrictionExterior e) : ¬OpenAdjacent (e a).1 v.val.1 := fun hv ↦
    interior_not_intervalBoundary ha (openAdjacent_intervalExterior_boundary s hr a v hv)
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
    have h := blockDistanceToIntervalEnds_lt_openExterior s hr a x hx
    exact (Nat.sub_le ..).trans h.le
  have hRate (b : ℕ) : -(c/12)*(b:ℝ)/W= -t*b := by unfold t; ring
  have hD := lintegral_gaussianPinnedIntervalVectors_sub_le OpenAdjacent (openMatrixLaw W ℓ) hW e a
    (hAdj a) hNoCut z hq hc.le D
    (fun x ↦ lintegral_openIntervalGaussianPinnedLeftDifference_le hW z hz s hr a x ha hq (by linarith) hC hc.le hSub hFull)
    (fun x ↦ lintegral_openIntervalPinnedCandidateDifference_le hW z s hr a x ha hq (by linarith) hC hc.le hSub hFull)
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

theorem lintegral_ringIntervalGaussianPinnedTraceWeight_sub_le (hW : 0<W) (z : ℂ) (hz : ‖z‖≤1)
    (s : ℕ) (hr : s+r≤m+3) (hr' : r<m+3) (a : Site W r) (ha : 0<blockDistanceToIntervalEnds a.1)
    (k : ℕ) (hk : 1≤k) (hk' : k≤2) {q C c : ℝ}
    (hq : 0<q) (hq' : q≤1/2) (hC : 0<C) (hc : 0<c)
    (hSub : BoxMinorEntryDecay (openMatrixLaw W r) openBlockDistance z a q C c)
    (hFull : BoxMinorEntryDecay (matrixLaw W (m+3)) cyclicBlockDistance z (boxIntervalSiteEmbedding W s hr a) q C c) :
    let e := boxIntervalSiteEmbedding W s hr
    let f := gaussianPinnedSampleRestrict Adjacent e a (fun y ↦ adjacent_boxInterval_iff s hr hr' a.1 y.1)
      (fun v hv ↦ interior_not_intervalBoundary ha (adjacent_intervalExterior_boundary s hr a v hv))
    (∫⁻ p, ENNReal.ofReal |gaussianPinnedTraceWeight Adjacent p.1 z (e a) p.2 k-
      gaussianPinnedTraceWeight OpenAdjacent (f p).1 z a (f p).2 k|
        ∂gaussianPinnedSampleLaw Adjacent (e a) (matrixLaw W (m+3)))≤
      ENNReal.ofReal (pinnedWeightLocalityPrefactor W k C c*
        Real.exp (-(((c/12)/W)*(blockDistanceToIntervalEnds a.1-1:ℕ))/16)) := by
  let e := boxIntervalSiteEmbedding W s hr
  let D := blockDistanceToIntervalEnds a.1-1
  let P := pinnedVectorPrefactor W C c
  let t := (c/12)/W
  let K := pinnedWeightDecaySumBound W t
  let d (x : Site W (m+3)) := cyclicBlockDistance (e a).1 x.1
  let d' (x : Site W r) := openBlockDistance a.1 x.1
  have hAdj (x y : Site W r) : Adjacent (e x).1 (e y).1 ↔ OpenAdjacent x.1 y.1 :=
    adjacent_boxInterval_iff s hr hr' x.1 y.1
  have hNoCut (v : RestrictionExterior e) : ¬Adjacent (e a).1 v.val.1 := fun hv ↦
    interior_not_intervalBoundary ha (adjacent_intervalExterior_boundary s hr a v hv)
  have hMap : MeasurePreserving (fun A : BandMatrix W (m+3) ↦ A.submatrix e e)
      (matrixLaw W (m+3)) (openMatrixLaw W r) :=
    ⟨(continuous_id.matrix_submatrix e e).measurable,matrixLaw_map_boxInterval W s hr hr'⟩
  have hCard : Fintype.card (AdjacentRowColumns Adjacent (e a))≤4*W := by
    have h := card_boxRowColumns_le_of_neighbors Adjacent (e a) (card_ring_minorBlockNeighbors_le_two _)
    change Fintype.card (AdjacentRowColumns Adjacent (e a))≤3*W+1 at h
    omega
  have ht : 0<t := by unfold t; positivity
  have hSum : (∑ x : Site W (m+3), Real.exp (-(t/8)*(d x : ℝ)))≤K :=
    sum_site_decay_le_of_block_decay (cyclicBlockDistance (e a).1) (t/8) _
      ((sum_cyclicBlockDecay_le (e a).1 (show 0<t/8 by positivity)).trans (min_le_right ..))
  have hDist (y : Site W r) : d (e y)≤d' y := cyclicBlockDistance_boxInterval_le s hr a y
  have hExt (x : Site W (m+3)) (hx : x∉Set.range e) : D≤d x := by
    have h := blockDistanceToIntervalEnds_lt_cyclicExterior s hr a x hx
    exact (Nat.sub_le ..).trans h.le
  have hRate (b : ℕ) : -(c/12)*(b:ℝ)/W= -t*b := by unfold t; ring
  have hD := lintegral_gaussianPinnedIntervalVectors_sub_le Adjacent (matrixLaw W (m+3)) hW e a
    (hAdj a) hNoCut z hq hc.le D
    (fun x ↦ lintegral_ringIntervalGaussianPinnedLeftDifference_le hW z hz s hr hr' a x ha hq (by linarith) hC hc.le hSub hFull)
    (fun x ↦ lintegral_ringIntervalPinnedCandidateDifference_le hW z s hr hr' a x ha hq (by linarith) hC hc.le hSub hFull)
  exact lintegral_gaussianPinnedTraceWeight_interval_sub_le_of_moments Adjacent
    (matrixLaw W (m+3)) (openMatrixLaw W r) hW e a hAdj hNoCut hMap hCard
    z hz k hk hk' (show 0<q/12 by positivity) (by linarith) P t K
    (one_le_pinnedVectorPrefactor hW C hc.le) ht.le (one_le_pinnedWeightDecaySumBound hW ht)
    d d' D hDist hExt hSum
    (fun x ↦ by
      simpa only [hRate,P,d,gaussianPinnedSampleLeft,gaussianPinnedSampleRight,gaussianPinnedSampleLaw] using
        lintegral_ringGaussianPinnedVectors_spatial_le hW z hz (e a) x hq hq' hc hFull)
    (fun y ↦ by
      simpa only [hRate,P,d',gaussianPinnedSampleLeft,gaussianPinnedSampleRight,gaussianPinnedSampleLaw] using
        lintegral_openGaussianPinnedVectors_spatial_le hW z hz a y hq hq' hc hSub)
    hD

end NHBandPoisson
