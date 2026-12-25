module

public import NHBandPoisson.SegmentWinnerEmbedding
public import NHBandPoisson.PoissonNearestTiePrefix
public import NHBandPoisson.FiniteSegmentSingleSwitch
public import NHBandPoisson.RingOpenOrderedSpectralCoupling

/-! An unfolded matrix can be restricted to its first few radial
ranks when the next rank lies beyond the segment competitor radius. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Metric Set

namespace NHBandPoisson

def bandSegmentUnfoldedPoints {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    (i : Fin (Fintype.card (Site W L))) : ℂ :=
  (s : ℂ)*(orderedEigenvalues A i-z)

def bandSegmentWinnerCount {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (A : BandMatrix W L) : ℕ :=
  (segmentWinnerLabels (bandSegmentUnfoldedPoints s z A) r).ncard-1

theorem measurable_bandSegmentWinnerCount {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandSegmentWinnerCount (W := W) (L := L) s z r) :=
  (Measurable.of_discrete : Measurable (fun n : ℕ ↦ n-1)).comp
    ((measurable_ncard_segmentWinnerLabels r).comp (measurable_unfoldedRingEigenvalues s z))

set_option maxHeartbeats 9000000 in
theorem exists_bandRadialPrefixEmbedding {W L : ℕ} (s : ℝ) (z : ℂ) (A : BandMatrix W L)
    (m : ℕ) (hd : m < Fintype.card (Site W L)) :
    ∃ e : Fin m ↪ Fin (Fintype.card (Site W L)),
      bandSegmentUnfoldedPoints s z A ∘ e = (fun j ↦ rankedUnfoldedBandSpectrum s z A j.val) ∧
      ∀ i ∉ range e, ‖rankedUnfoldedBandSpectrum s z A m‖ ≤ ‖bandSegmentUnfoldedPoints s z A i‖ := by
  let d := Fintype.card (Site W L)
  let x := bandSegmentUnfoldedPoints s z A
  let f (i : Fin d) := ‖x i‖
  let key (i : Fin d) := toLex (f i,i)
  obtain ⟨e,hRank⟩ := exists_equiv_finiteStrictRank key
    (fun _ _ h ↦ congrArg (fun k ↦ (ofLex k).2) h)
  have hRank' (i : Fin d) : (e i).val = finiteTieRank f i := hRank i
  let read (k : ℕ) (hk : k < d) := e.symm ⟨k,by simpa only [Fintype.card_fin] using hk⟩
  have hRead (k : ℕ) (hk : k < d) : (e (read k hk)).val = k :=
    congrArg Fin.val (e.apply_symm_apply _)
  have hx (k : ℕ) (hk : k < d) : x (read k hk) = rankedUnfoldedBandSpectrum s z A k :=
    (finiteRankedReadout_eq x 0 ((hRank' _).symm.trans (hRead k hk))).symm
  let e₀ : Fin m ↪ Fin d := ⟨fun j ↦ read j.val (j.isLt.trans hd),fun _ _ h ↦
    Fin.ext (congrArg (fun k : Fin (Fintype.card (Fin d)) ↦ k.val) (e.symm.injective h))⟩
  have hY : x ∘ e₀ = (fun j : Fin m ↦ rankedUnfoldedBandSpectrum s z A j.val) :=
    funext fun j ↦ hx j.val (j.isLt.trans hd)
  have hBound (i : Fin d) (hi : i ∉ range e₀) : m ≤ (e i).val := by
    by_contra! h
    apply hi
    refine ⟨⟨(e i).val,h⟩,?_⟩
    change e.symm _ = i
    exact e.symm_apply_eq.mpr rfl
  refine ⟨e₀,hY,fun i hi ↦ ?_⟩
  have hLow : ‖x (read m hd)‖ ≤ ‖x i‖ := score_le_of_finiteTieRank_le (s := f) (by
    rw [← hRank', ← hRank', hRead m hd]
    exact hBound i hi)
  rwa [hx m hd] at hLow

set_option maxHeartbeats 9500000 in
theorem bandSegment_radialPrefix {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (A : BandMatrix W L)
    (m : ℕ) (hm : 0 < m) (hd : m < Fintype.card (Site W L))
    (hFar : ‖rankedUnfoldedBandSpectrum s z A 0‖+2*r < ‖rankedUnfoldedBandSpectrum s z A m‖) :
    let y (i : Fin m) := rankedUnfoldedBandSpectrum s z A i.val
    bandSegmentWinnerCount s z r A = (segmentWinnerLabels y r).ncard-1 ∧
      nearestTieTimes (bandSegmentUnfoldedPoints s z A) ∩ Ioo 0 r = nearestTieTimes y ∩ Ioo 0 r := by
  intro y
  let x := bandSegmentUnfoldedPoints s z A
  obtain ⟨e₀,hY,hLow⟩ := exists_bandRadialPrefixEmbedding s z A m hd
  let j₀ : Fin m := ⟨0,hm⟩
  have hY₀ : x (e₀ j₀) = rankedUnfoldedBandSpectrum s z A 0 := congrFun hY j₀
  have hOutside (i : Fin (Fintype.card (Site W L))) (hi : i ∉ range e₀) (t : ℝ) (ht : t ∈ Icc 0 r) :
      dist (x (e₀ j₀)) (t : ℂ) < dist (x i) (t : ℂ) := by
    apply dist_lt_of_norm_gap_on_segment ht
    rw [hY₀]
    exact hFar.trans_le (hLow i hi)
  constructor
  · change (segmentWinnerLabels x r).ncard-1 = _
    rw [segmentWinnerLabels_eq_image_of_far_outside x e₀ j₀ r hOutside,
      ncard_image_of_injective _ e₀.injective, hY]
  · change nearestTieTimes x ∩ Ioo 0 r = _
    rw [nearestTieTimes_inter_Ioo_eq_of_far_outside x e₀ j₀ r hOutside,hY]

end NHBandPoisson
