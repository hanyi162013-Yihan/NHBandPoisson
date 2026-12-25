module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Log

/-! Maximal binary blocks give interval covers with at most two
blocks at each scale, including on a line padded to a power of two. -/

@[expose] public section

namespace NHBandPoisson

def ginibreDyadicBlock (b j : ℕ) : Finset ℕ :=
  Finset.Ico (j*2^b) ((j+1)*2^b)

def ginibreDyadicContained (b j l r : ℕ) : Prop :=
  l≤j*2^b ∧ (j+1)*2^b≤r

instance (b j l r : ℕ) : Decidable (ginibreDyadicContained b j l r) := by
  unfold ginibreDyadicContained
  infer_instance

def ginibreDyadicMaximalIndices (d b l r : ℕ) : Finset ℕ :=
  (Finset.range (2^(d-b))).filter fun j ↦
    ginibreDyadicContained b j l r ∧ (b=d ∨ ¬ginibreDyadicContained (b+1) (j/2) l r)

theorem ginibreDyadicBlock_card (b j : ℕ) : (ginibreDyadicBlock b j).card=2^b := by
  rw [ginibreDyadicBlock,Nat.card_Ico,Nat.add_mul,one_mul,Nat.add_sub_cancel_left]

theorem mem_ginibreDyadicBlock_iff {b j x : ℕ} :
    x∈ginibreDyadicBlock b j ↔ x/2^b=j := by
  have h : 0<(2:ℕ)^b := Nat.pow_pos (by decide)
  rw [ginibreDyadicBlock,Finset.mem_Ico,← Nat.le_div_iff_mul_le h,← Nat.div_lt_iff_lt_mul h]
  omega

theorem ginibreDyadicBlock_subset_interval {b j l r : ℕ} (h : ginibreDyadicContained b j l r) :
    ginibreDyadicBlock b j ⊆ Finset.Ico l r := by
  intro i hi
  rw [ginibreDyadicBlock,Finset.mem_Ico] at hi
  exact Finset.mem_Ico.mpr ⟨h.1.trans hi.1,hi.2.trans_le h.2⟩

theorem ginibreDyadicBlock_subset_parent (b j : ℕ) :
    ginibreDyadicBlock b j ⊆ ginibreDyadicBlock (b+1) (j/2) := by
  intro x hx
  rw [mem_ginibreDyadicBlock_iff] at hx ⊢
  rw [pow_succ,← Nat.div_div_eq_div_mul,hx]

private theorem ginibreDyadicContained_mono_index {b j l r p q : ℕ}
    (hp : ginibreDyadicContained b p l r) (hq : ginibreDyadicContained b q l r)
    (hj₁ : p≤j) (hj₂ : j≤q) : ginibreDyadicContained b j l r :=
  ⟨hp.1.trans (Nat.mul_le_mul_right _ hj₁),
    (Nat.mul_le_mul_right _ (Nat.succ_le_succ hj₂)).trans hq.2⟩

private theorem ginibreDyadicContained_parent_of_pair {b j l r : ℕ}
    (h₀ : ginibreDyadicContained b (2*j) l r) (h₁ : ginibreDyadicContained b (2*j+1) l r) :
    ginibreDyadicContained (b+1) j l r := by
  unfold ginibreDyadicContained at *
  rw [pow_succ]
  exact ⟨h₀.1.trans_eq (by ring),le_of_eq_of_le (by ring) h₁.2⟩

theorem ginibreDyadicMaximalIndices_card_le (d b l r : ℕ) :
    (ginibreDyadicMaximalIndices d b l r).card≤2 := by
  let s := ginibreDyadicMaximalIndices d b l r
  by_cases heq : b=d
  · subst b
    have h : (ginibreDyadicMaximalIndices d d l r).card≤(Finset.range (2^(d-d))).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simpa only [Nat.sub_self,pow_zero,Finset.card_range] using h.trans (by simp)
  by_cases hs : s.Nonempty
  · let m := s.min' hs
    let M := s.max' hs
    have hM : M∈s := Finset.max'_mem s hs
    have hm : m∈s := Finset.min'_mem s hs
    have hData (j : ℕ) (hj : j∈s) :
        ginibreDyadicContained b j l r ∧ ¬ginibreDyadicContained (b+1) (j/2) l r := by
      have h := (Finset.mem_filter.mp hj).2
      exact ⟨h.1,h.2.resolve_left heq⟩
    have hSub : s ⊆ {m,M} := by
      intro j hj
      by_contra h
      have hne₁ : j≠m := fun h' ↦ h (by simp [h'])
      have hne₂ : j≠M := fun h' ↦ h (by simp [h'])
      have hjm : m<j := lt_of_le_of_ne (Finset.min'_le _ _ hj) hne₁.symm
      have hjM : j<M := lt_of_le_of_ne (Finset.le_max' _ _ hj) hne₂
      let u := j/2
      have hu : j=2*u ∨ j=2*u+1 := by unfold u; omega
      have hJ := hData j hj
      apply hJ.2
      change ginibreDyadicContained (b+1) u l r
      rcases hu with hu | hu
      · have h₁ := ginibreDyadicContained_mono_index hJ.1 (hData M hM).1
          (Nat.le_succ j) (Nat.succ_le_of_lt hjM)
        exact ginibreDyadicContained_parent_of_pair (hu ▸ hJ.1) (hu ▸ h₁)
      · have h₀ := ginibreDyadicContained_mono_index (hData m hm).1 hJ.1
          (show m≤2*u by omega) (show 2*u≤j by omega)
        exact ginibreDyadicContained_parent_of_pair h₀ (hu ▸ hJ.1)
    exact (Finset.card_le_card hSub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  · change s.card≤2
    rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.card_empty]
    decide

theorem exists_mem_ginibreDyadicMaximalBlock {d l r x : ℕ} (hr : r≤2^d)
    (hx : x∈Finset.Ico l r) :
    ∃ b≤d, ∃ j∈ginibreDyadicMaximalIndices d b l r, x∈ginibreDyadicBlock b j := by
  have hx' := Finset.mem_Ico.mp hx
  let s := (Finset.range (d+1)).filter (fun b ↦ ginibreDyadicContained b (x/2^b) l r)
  have h₀ : 0∈s := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (Nat.zero_lt_succ d),?_⟩
    simp only [ginibreDyadicContained,pow_zero,Nat.div_one,Nat.mul_one]
    omega
  let b := s.max' ⟨0,h₀⟩
  have hb : b∈s := Finset.max'_mem _ _
  have hD : b≤d := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
  let j := x/2^b
  have hJ : j<2^(d-b) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0<(2:ℕ)))).mpr
    rw [← pow_add,Nat.sub_add_cancel hD]
    exact hx'.2.trans_le hr
  have hC : ginibreDyadicContained b j l r := (Finset.mem_filter.mp hb).2
  refine ⟨b,hD,j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hJ,hC,?_⟩,
    mem_ginibreDyadicBlock_iff.mpr rfl⟩
  by_cases he : b=d
  · exact Or.inl he
  · right
    intro hp
    have hp' : b+1∈s := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by omega),?_⟩
      rw [pow_succ,← Nat.div_div_eq_div_mul]
      exact hp
    have hMax := Finset.le_max' s (b+1) hp'
    change b+1≤b at hMax
    omega

private theorem ginibreDyadicContained_of_subset_interval {b j l r : ℕ}
    (h : ginibreDyadicBlock b j ⊆ Finset.Ico l r) : ginibreDyadicContained b j l r := by
  have hp : j*2^b < (j+1)*2^b :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j) (Nat.pow_pos (by decide))
  have hlo : j*2^b∈ginibreDyadicBlock b j := Finset.mem_Ico.mpr ⟨le_rfl,hp⟩
  have hhi : (j+1)*2^b-1∈ginibreDyadicBlock b j :=
    Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  exact ⟨(Finset.mem_Ico.mp (h hlo)).1,by have hk := (Finset.mem_Ico.mp (h hhi)).2; omega⟩

theorem ginibreDyadicBlock_subset_of_inter {b c i j x : ℕ} (hb : b≤c)
    (hx : x∈ginibreDyadicBlock b i) (hx' : x∈ginibreDyadicBlock c j) :
    ginibreDyadicBlock b i ⊆ ginibreDyadicBlock c j := by
  intro y hy
  simp only [mem_ginibreDyadicBlock_iff] at hx hx' hy ⊢
  have hDiv (u : ℕ) : u/2^c=(u/2^b)/2^(c-b) := by
    rw [Nat.div_div_eq_div_mul,← pow_add,Nat.add_sub_of_le hb]
  rw [hDiv y,hy,← hx,← hDiv x,hx']

theorem disjoint_ginibreDyadicMaximalBlocks {d b c l r i j : ℕ}
    (hb : b≤d) (hc : c≤d) (hi : i∈ginibreDyadicMaximalIndices d b l r)
    (hj : j∈ginibreDyadicMaximalIndices d c l r) (hne : (b,i)≠(c,j)) :
    Disjoint (ginibreDyadicBlock b i) (ginibreDyadicBlock c j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  have hLt {u v a z : ℕ} (hv : v≤d) (huv : u<v)
      (ha : a∈ginibreDyadicMaximalIndices d u l r)
      (hz : z∈ginibreDyadicMaximalIndices d v l r)
      (hp : x∈ginibreDyadicBlock u a) (hq : x∈ginibreDyadicBlock v z) : False := by
    have hU : u≠d := by omega
    have hA := ((Finset.mem_filter.mp ha).2.2).resolve_left hU
    apply hA
    have hP := ginibreDyadicBlock_subset_of_inter (Nat.succ_le_of_lt huv)
      (ginibreDyadicBlock_subset_parent u a hp) hq
    exact ginibreDyadicContained_of_subset_interval
      (hP.trans (ginibreDyadicBlock_subset_interval (Finset.mem_filter.mp hz).2.1))
  rcases lt_trichotomy b c with h | rfl | h
  · exact hLt hc h hi hj hx hx'
  · exact hne (Prod.ext rfl ((mem_ginibreDyadicBlock_iff.mp hx).symm.trans
      (mem_ginibreDyadicBlock_iff.mp hx')))
  · exact hLt hb h hj hi hx' hx

def ginibreDyadicCover (d l r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (d+1)).sigma (fun b ↦ ginibreDyadicMaximalIndices d b l r) |>.map
    ⟨fun p ↦ (p.1,p.2),fun ⟨_,_⟩ ⟨_,_⟩ h ↦ by cases h; rfl⟩

theorem mem_ginibreDyadicCover {d l r b j : ℕ} :
    (b,j) ∈ ginibreDyadicCover d l r ↔ b≤d ∧ j∈ginibreDyadicMaximalIndices d b l r := by
  unfold ginibreDyadicCover
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨u,v⟩,h,he⟩
    change (u,v)=(b,j) at he
    cases he
    rw [Finset.mem_sigma,Finset.mem_range] at h
    exact ⟨Nat.le_of_lt_succ h.1,h.2⟩
  · rintro ⟨hb,hj⟩
    exact ⟨⟨b,j⟩,Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hb),hj⟩,rfl⟩

theorem biUnion_ginibreDyadicCover {d l r : ℕ} (hr : r≤2^d) :
    (ginibreDyadicCover d l r).biUnion (fun p ↦ ginibreDyadicBlock p.1 p.2) = Finset.Ico l r := by
  ext x
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨b,j⟩,hp,hx⟩
    exact ginibreDyadicBlock_subset_interval
      (Finset.mem_filter.mp (mem_ginibreDyadicCover.mp hp).2).2.1 hx
  · intro hx
    obtain ⟨b,hb,j,hj,hx'⟩ := exists_mem_ginibreDyadicMaximalBlock hr hx
    exact ⟨(b,j),mem_ginibreDyadicCover.mpr ⟨hb,hj⟩,hx'⟩

theorem pairwiseDisjoint_ginibreDyadicCover (d l r : ℕ) :
    (ginibreDyadicCover d l r : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ ginibreDyadicBlock p.1 p.2) := by
  rintro ⟨b,i⟩ hi ⟨c,j⟩ hj hne
  obtain ⟨hb,hi'⟩ := mem_ginibreDyadicCover.mp hi
  obtain ⟨hc,hj'⟩ := mem_ginibreDyadicCover.mp hj
  exact disjoint_ginibreDyadicMaximalBlocks hb hc hi' hj' hne

end NHBandPoisson
