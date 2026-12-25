module

public import NHBandPoisson.SegmentProperTiePairs
public import NHBandPoisson.NearestTieTimesPositiveScale

/-! Each transversal nearest tie is marked by the two competing
points in the order of their projections along the segment. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

abbrev SegmentSwitchMark := ℝ × (ℂ × ℂ)

def directedSegmentSwitchMarks {I : Type*} (x y : I → ℂ) (r : ℝ) : Set SegmentSwitchMark :=
  {p | ∃ i j : I, (x i).re < (x j).re ∧ p.1 ∈ Ioo 0 r ∧
    (∀ k, dist (x i) (p.1:ℂ) ≤ dist (x k) (p.1:ℂ)) ∧
    dist (x i) (p.1:ℂ) = dist (x j) (p.1:ℂ) ∧ p.2 = (y i,y j)}

def directedLineSwitchPairs {I : Type*} (x : I → ℂ) : Set (I × I) :=
  {p | (x p.1).re < (x p.2).re ∧
    ∀ k, dist (x p.1) ((segmentPairTime x p):ℂ) ≤ dist (x k) ((segmentPairTime x p):ℂ)}

def directedSegmentSwitchPairs {I : Type*} (x : I → ℂ) (r : ℝ) : Set (I × I) :=
  {p | (x p.1).re < (x p.2).re ∧ segmentPairTime x p ∈ Ioo 0 r ∧
    ∀ k, dist (x p.1) ((segmentPairTime x p):ℂ) ≤ dist (x k) ((segmentPairTime x p):ℂ)}

def segmentPairMark {I : Type*} (x y : I → ℂ) (p : I × I) : SegmentSwitchMark :=
  (segmentPairTime x p,y p.1,y p.2)

theorem directedSegmentSwitchMarks_eq_image {I : Type*} (x y : I → ℂ) (r : ℝ) :
    directedSegmentSwitchMarks x y r = segmentPairMark x y '' directedSegmentSwitchPairs x r := by
  ext p
  constructor
  · rintro ⟨i,j,hRe,hT,hMin,hEq,hMark⟩
    have hTime : segmentPairTime x (i,j) = p.1 := realBisectorTime_eq_of_dist_eq hRe.ne' hEq
    exact ⟨(i,j),⟨hRe,hTime.symm ▸ hT,hTime.symm ▸ hMin⟩,Prod.ext hTime hMark.symm⟩
  · rintro ⟨⟨i,j⟩,⟨hRe,hT,hMin⟩,rfl⟩
    exact ⟨i,j,hRe,hT,hMin,dist_eq_at_realBisectorTime hRe.ne',rfl⟩

theorem time_mem_nearestTieTimes_of_directedSegmentSwitchMark {I : Type*} {x y : I → ℂ}
    {r : ℝ} {p : SegmentSwitchMark} (hp : p ∈ directedSegmentSwitchMarks x y r) :
    p.1 ∈ nearestTieTimes x ∩ Ioo 0 r := by
  rcases hp with ⟨i,j,hRe,hT,hMin,hEq,_⟩
  exact ⟨⟨i,j,fun h ↦ hRe.ne (congrArg (fun k ↦ (x k).re) h),hMin,hEq⟩,hT⟩

theorem directedSegmentSwitchMarks_eq_of_far_outside {I J : Type*} (x y : I → ℂ)
    (f : J → I) (j₀ : J) (r : ℝ)
    (hFar : ∀ i ∉ range f, ∀ t ∈ Icc 0 r, dist (x (f j₀)) (t:ℂ) < dist (x i) (t:ℂ)) :
    directedSegmentSwitchMarks x y r = directedSegmentSwitchMarks (x ∘ f) (y ∘ f) r := by
  ext p
  constructor
  · rintro ⟨i,j,hRe,hT,hMin,hEq,hMark⟩
    have hMinJ (k : I) : dist (x j) (p.1:ℂ) ≤ dist (x k) (p.1:ℂ) := hEq ▸ hMin k
    have hI : i ∈ range f := by
      by_contra h
      exact (hFar i h p.1 (Ioo_subset_Icc_self hT)).not_ge (hMin (f j₀))
    have hJ : j ∈ range f := by
      by_contra h
      exact (hFar j h p.1 (Ioo_subset_Icc_self hT)).not_ge (hMinJ (f j₀))
    obtain ⟨u,rfl⟩ := hI
    obtain ⟨v,rfl⟩ := hJ
    exact ⟨u,v,hRe,hT,fun k ↦ hMin (f k),hEq,hMark⟩
  · rintro ⟨i,j,hRe,hT,hMin,hEq,hMark⟩
    refine ⟨f i,f j,hRe,hT,fun k ↦ ?_,hEq,hMark⟩
    by_cases hk : k ∈ range f
    · obtain ⟨v,rfl⟩ := hk
      exact hMin v
    · exact (hMin j₀).trans (hFar k hk p.1 (Ioo_subset_Icc_self hT)).le

theorem mem_directedSegmentSwitchMarks_positiveScale_iff {I : Type*} (x y : I → ℂ)
    {c : ℝ} (hc : 0 < c) (r : ℝ) (t : ℝ) (m : ℂ × ℂ) :
    (c*t,m) ∈ directedSegmentSwitchMarks (fun i ↦ (c:ℂ)*x i) y (c*r) ↔
      (t,m) ∈ directedSegmentSwitchMarks x y r := by
  have hRe (i : I) : (((c:ℂ)*x i)).re = c*(x i).re := by
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hT : c*t ∈ Ioo 0 (c*r) ↔ t ∈ Ioo 0 r := by
    change (0 < c*t ∧ c*t < c*r) ↔ (0 < t ∧ t < r)
    rw [← mul_zero c,mul_lt_mul_iff_of_pos_left hc,mul_lt_mul_iff_of_pos_left hc,mul_zero]
  simp only [directedSegmentSwitchMarks,mem_ofPred_eq,hRe,hT,dist_positiveScale_realCenter _ hc,
    mul_lt_mul_iff_of_pos_left hc,mul_le_mul_iff_of_pos_left hc]
  exact exists_congr fun i ↦ exists_congr fun j ↦
    ⟨fun h ↦ ⟨h.1,h.2.1,h.2.2.1,mul_left_cancel₀ hc.ne' h.2.2.2.1,h.2.2.2.2⟩,
      fun h ↦ ⟨h.1,h.2.1,h.2.2.1,congrArg (fun t ↦ c*t) h.2.2.2.1,h.2.2.2.2⟩⟩

theorem directedSegmentSwitchMarks_positiveScale {I : Type*} (x y : I → ℂ)
    {c : ℝ} (hc : 0 < c) (r : ℝ) :
    directedSegmentSwitchMarks (fun i ↦ (c:ℂ)*x i) y (c*r) =
      (fun p : SegmentSwitchMark ↦ (c*p.1,p.2)) '' directedSegmentSwitchMarks x y r := by
  ext p
  rcases p with ⟨t,m⟩
  constructor
  · intro hp
    have ht : c*(t/c) = t := by rw [mul_comm,div_mul_cancel₀ _ hc.ne']
    exact ⟨(t/c,m),(mem_directedSegmentSwitchMarks_positiveScale_iff x y hc r (t/c) m).mp
      (by simpa only [ht] using hp),Prod.ext ht rfl⟩
  · rintro ⟨⟨s,n⟩,hs,hp⟩
    change (c*s,n) = (t,m) at hp
    rw [← hp]
    exact (mem_directedSegmentSwitchMarks_positiveScale_iff x y hc r s n).mpr hs

theorem directedSegmentSwitchMarks_eq_image_rescale {I : Type*} (x y : I → ℂ)
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b) :
    directedSegmentSwitchMarks x y b =
      (fun p : SegmentSwitchMark ↦ ((b/r)*p.1,p.2)) ''
        directedSegmentSwitchMarks (fun i ↦ ((r/b:ℝ):ℂ)*x i) y r := by
  have he := directedSegmentSwitchMarks_positiveScale x y (div_pos hr hb) b
  rw [div_mul_cancel₀ r hb.ne'] at he
  rw [he,image_image]
  have hId : (fun p : SegmentSwitchMark ↦ ((b/r)*((r/b)*p.1),p.2)) = id := by
    funext p
    apply Prod.ext
    · change (b/r)*(r/b*p.1) = p.1
      field_simp [hr.ne',hb.ne']
    · rfl
  rw [hId,image_id]

end NHBandPoisson
