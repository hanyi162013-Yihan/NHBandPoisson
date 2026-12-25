module

public import NHBandPoisson.GinibreFrameOrderedClosure

/-! Half-open slices of the ring in the chosen cut order, with exact
concatenation for noncommutative products. -/

@[expose] public section

namespace NHBandPoisson

def ginibreIntervalSite {L l r : ℕ} (hr : r≤L) (i : Fin (r-l)) : Fin L :=
  ⟨l+i.val,by have hi := i.isLt; omega⟩

def ginibreIntervalSlice {L : ℕ} {X : Type*} (x : Fin L → X)
    (l r : ℕ) (hr : r≤L) (i : Fin (r-l)) : X :=
  x (ginibreIntervalSite hr i)

theorem ginibreIntervalSlice_zero_eq_prefix {L : ℕ} {X : Type*} (x : Fin L → X) (i : Fin L) :
    ginibreIntervalSlice x 0 i.val i.isLt.le = ginibreFramePrefix x i := by
  funext j
  unfold ginibreIntervalSlice ginibreFramePrefix ginibreIntervalSite
  congr 1
  apply Fin.ext
  simp

theorem list_ginibreIntervalSlice_append {L : ℕ} {X : Type*} (x : Fin L → X)
    {l m r : ℕ} (hl : l≤m) (hm : m≤r) (hr : r≤L) :
    List.ofFn (ginibreIntervalSlice x l m (hm.trans hr)) ++
      List.ofFn (ginibreIntervalSlice x m r hr) =
        List.ofFn (ginibreIntervalSlice x l r hr) := by
  apply List.ext_getElem
  · simp only [List.length_append,List.length_ofFn]
    omega
  · intro i hi hi'
    rw [List.getElem_ofFn]
    by_cases h : i<m-l
    · rw [List.getElem_append_left (by simpa only [List.length_ofFn] using h),List.getElem_ofFn]
      rfl
    · rw [List.getElem_append_right (by simpa only [List.length_ofFn] using Nat.le_of_not_gt h),
        List.getElem_ofFn]
      unfold ginibreIntervalSlice ginibreIntervalSite
      congr 1
      apply Fin.ext
      simp only [List.length_ofFn]
      omega

theorem prod_ginibreIntervalSlice_mul {L : ℕ} {G : Type*} [Monoid G] (x : Fin L → G)
    {l m r : ℕ} (hl : l≤m) (hm : m≤r) (hr : r≤L) :
    (List.ofFn (ginibreIntervalSlice x l m (hm.trans hr))).prod *
      (List.ofFn (ginibreIntervalSlice x m r hr)).prod =
        (List.ofFn (ginibreIntervalSlice x l r hr)).prod := by
  rw [← List.prod_append,list_ginibreIntervalSlice_append x hl hm hr]

theorem sum_ginibreIntervalSlice_add {L : ℕ} {G : Type*} [AddCommMonoid G] (x : Fin L → G)
    {l m r : ℕ} (hl : l≤m) (hm : m≤r) (hr : r≤L) :
    (∑ i, ginibreIntervalSlice x l m (hm.trans hr) i) +
      (∑ i, ginibreIntervalSlice x m r hr i) =
        ∑ i, ginibreIntervalSlice x l r hr i := by
  simp only [← List.sum_ofFn,← List.sum_append,list_ginibreIntervalSlice_append x hl hm hr]

theorem ginibreIntervalSlice_prefix {L : ℕ} {X : Type*} (x : Fin L → X)
    {l r : ℕ} (hr : r≤L) (i : Fin (r-l)) :
    ginibreFramePrefix (ginibreIntervalSlice x l r hr) i =
      ginibreIntervalSlice x l (l+i.val) (ginibreIntervalSite hr i).isLt.le ∘
        (Fin.cast (show i.val=(l+i.val)-l by omega)) := by
  funext j
  rfl

end NHBandPoisson
