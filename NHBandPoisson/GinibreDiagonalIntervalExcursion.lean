module

public import NHBandPoisson.GinibreDiagonalIntervalExponential

/-! Additive diagonal excursions over disjoint intervals are
dominated by the constant-weight Gaussian support function. -/

@[expose] public noncomputable section

open scoped InnerProductSpace NNReal

namespace NHBandPoisson

variable {L : ℕ}
local notation "J" => Fin L
local notation "H" => EuclideanSpace ℝ (Fin 1)
local notation "E" => EuclideanSpace ℝ (J × Fin 1)
local notation "B" => (fun _ : J ↦ ContinuousLinearMap.id ℝ H)

def ginibreScalarCutIntervalSum (z : E) (s : Finset J) : ℝ :=
  ∑ i∈s, z (i,0)

private theorem ginibreScalarCutIntervalSum_realized (z : E) (s : Finset J) :
    ∃ u : H, ⟪z, ginibreIntervalNormalizedSketch B s u⟫_ℝ=|ginibreScalarCutIntervalSum z s| := by
  by_cases hs : s.Nonempty
  · let t := if 0≤ginibreScalarCutIntervalSum z s then (1:ℝ) else -1
    let u : H := WithLp.toLp 2 (fun _ ↦ t)
    have ht : |t|=1 := by unfold t; split <;> norm_num
    have hU : ‖u‖=1 := by
      have he : ‖u‖^2=1^2 := by
        rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one]
        change t^2=1^2
        rw [← sq_abs,ht]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp he
    have hW : ginibreIntervalMaximumWeight B s u=1 := by
      unfold ginibreIntervalMaximumWeight
      change (s.sup fun _ ↦ ‖u‖₊)=1
      rw [Finset.sup_const hs]
      exact NNReal.eq hU
    refine ⟨u,?_⟩
    rw [PiLp.inner_apply,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_one,ginibreIntervalNormalizedSketch_apply,hW,NNReal.coe_one,inv_one,
      one_mul,RCLike.inner_apply,starRingEnd_apply,star_trivial,ContinuousLinearMap.id_apply]
    change (∑ i : J, (if i∈s then t else 0)*z (i,0))=|ginibreScalarCutIntervalSum z s|
    simp_rw [show ∀ i : J, (if i∈s then t else 0)*z (i,0)=
      if i∈s then t*z (i,0) else 0 by intro i; split <;> simp]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.mul_sum]
    change t*ginibreScalarCutIntervalSum z s=_
    unfold t
    split_ifs with h
    · rw [one_mul,abs_of_nonneg h]
    · rw [neg_one_mul,abs_of_nonpos (le_of_not_ge h)]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
    refine ⟨0,?_⟩
    have hZ : ginibreIntervalNormalizedSketch B ∅ (0:H)=0 := by
      ext i
      simp [ginibreIntervalNormalizedSketch_apply]
    rw [hZ,inner_zero_right]
    simp [ginibreScalarCutIntervalSum]

theorem sum_abs_ginibreScalarCutIntervalSum_le_support
    (z : E) (ss : Finset (Finset J)) (j : ℕ) (hCard : ss.card≤j)
    (hI : ∀ s∈ss, s∈ginibreCutIntervals L) (hD : (ss:Set (Finset J)).PairwiseDisjoint id) :
    (∑ s∈ss, |ginibreScalarCutIntervalSum z s|)≤
      ginibreLinearSupport (ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j) z := by
  classical
  choose u hu using fun s : Finset J ↦ ginibreScalarCutIntervalSum_realized z s
  let A := ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j
  let w := ∑ s∈ss, ginibreIntervalNormalizedSketch B s (u s)
  have hw : w∈A := ⟨ss,u,hCard,hI,hD,rfl⟩
  have hA (a : E) (ha : a∈A) : ‖a‖≤Real.sqrt (Fintype.card J:ℝ) :=
    norm_le_of_mem_ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j ha
  have h := le_csSup (bddAbove_ginibreLinearSupport_values hA z) (Set.mem_image_of_mem _ hw)
  change ⟪z, w⟫_ℝ≤ginibreLinearSupport A z at h
  unfold w at h
  rw [inner_sum] at h
  simpa only [hu] using h

def ginibreCutIntervalInitialSegment (s : Finset J) (t : Fin (L+1)) : Finset J :=
  s.filter fun i ↦ i.val<t.val

theorem ginibreCutIntervalInitialSegment_mem {s : Finset J} (hs : s∈ginibreCutIntervals L)
    (t : Fin (L+1)) : ginibreCutIntervalInitialSegment s t∈ginibreCutIntervals L := by
  obtain ⟨l,r,hr,rfl⟩ := hs
  refine ⟨l,min r t.val,(min_le_left _ _).trans hr,?_⟩
  ext i
  simp only [ginibreCutIntervalInitialSegment,Finset.mem_filter,mem_ginibreCutInterval,
    Finset.mem_Ico,lt_min_iff]
  tauto

def ginibreCutIntervalExcursion (z : E) (s : Finset J) : ℝ :=
  (Finset.univ : Finset (Fin (L+1))).sup' Finset.univ_nonempty
    (fun t ↦ |ginibreScalarCutIntervalSum z (ginibreCutIntervalInitialSegment s t)|)

theorem sum_ginibreCutIntervalExcursion_le_support
    (z : E) (ss : Finset (Finset J)) (j : ℕ) (hCard : ss.card≤j)
    (hI : ∀ s∈ss, s∈ginibreCutIntervals L) (hD : (ss:Set (Finset J)).PairwiseDisjoint id) :
    (∑ s∈ss, ginibreCutIntervalExcursion z s)≤
      ginibreLinearSupport (ginibreDisjointIntervalVectors B (ginibreCutIntervals L) j) z := by
  classical
  have h (s : Finset J) : ∃ t : Fin (L+1), ginibreCutIntervalExcursion z s =
      |ginibreScalarCutIntervalSum z (ginibreCutIntervalInitialSegment s t)| := by
    obtain ⟨t,_,ht⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin (L+1))).Nonempty)
      (fun t ↦ |ginibreScalarCutIntervalSum z (ginibreCutIntervalInitialSegment s t)|)
    exact ⟨t,ht⟩
  choose t ht using h
  let p (s : Finset J) := ginibreCutIntervalInitialSegment s (t s)
  let es := ss.filter fun s ↦ (p s).Nonempty
  let v := es.image p
  have hp (s : Finset J) : p s⊆s := Finset.filter_subset _ _
  have hMem : ∀ r∈v, r∈ginibreCutIntervals L := by
    intro r hr
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hr
    exact ginibreCutIntervalInitialSegment_mem (hI s (Finset.mem_filter.mp hs).1) _
  have hD' : (v:Set (Finset J)).PairwiseDisjoint id := by
    intro a ha b hb hab
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hb
    have hsr : s≠r := fun he ↦ hab (congrArg p he)
    exact (hD (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hr).1 hsr).mono (hp s) (hp r)
  have hInj : Set.InjOn p (es:Set (Finset J)) := by
    intro a ha b hb he
    by_contra hab
    obtain ⟨i,hi⟩ := (Finset.mem_filter.mp ha).2
    have hd := hD (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
    exact Finset.disjoint_left.mp hd (hp a hi) (hp b (he ▸ hi))
  have hSum : (∑ s∈v, |ginibreScalarCutIntervalSum z s|) =
      ∑ s∈ss, ginibreCutIntervalExcursion z s := by
    unfold v
    rw [Finset.sum_image hInj]
    simp_rw [ht]
    unfold es
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro s hs
    by_cases he : (p s).Nonempty
    · simp [he,p]
    · have hz : p s=∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simp [hz,ginibreScalarCutIntervalSum,p] at *
  rw [← hSum]
  exact sum_abs_ginibreScalarCutIntervalSum_le_support z v j
    ((Finset.card_image_le).trans ((Finset.card_filter_le _ _).trans hCard)) hMem hD'

end NHBandPoisson
