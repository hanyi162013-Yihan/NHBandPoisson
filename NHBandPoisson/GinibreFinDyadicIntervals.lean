module

public import NHBandPoisson.GinibreDyadicIntervals

/-! Padded binary interval covers transported to a finite line. -/

@[expose] public section

namespace NHBandPoisson

def ginibreFinDyadicBlock (L b j : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i ↦ i.val∈ginibreDyadicBlock b j

def ginibreCutInterval (L l r : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i ↦ i.val∈Finset.Ico l r

def ginibreCutIntervals (L : ℕ) : Set (Finset (Fin L)) :=
  {s | ∃ l r : ℕ, r≤L ∧ s=ginibreCutInterval L l r}

@[simp] theorem mem_ginibreFinDyadicBlock {L b j : ℕ} {i : Fin L} :
    i∈ginibreFinDyadicBlock L b j ↔ i.val∈ginibreDyadicBlock b j := by
  simp [ginibreFinDyadicBlock]

@[simp] theorem mem_ginibreCutInterval {L l r : ℕ} {i : Fin L} :
    i∈ginibreCutInterval L l r ↔ i.val∈Finset.Ico l r := by
  simp [ginibreCutInterval]

theorem card_ginibreFinDyadicBlock_le (L b j : ℕ) :
    (ginibreFinDyadicBlock L b j).card≤2^b := by
  rw [← ginibreDyadicBlock_card b j,← Finset.card_map Fin.valEmbedding]
  apply Finset.card_le_card
  rintro _ hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
  exact mem_ginibreFinDyadicBlock.mp hi

theorem biUnion_ginibreFinDyadicCover (L : ℕ) {d l r : ℕ} (hr : r≤2^d) :
    (ginibreDyadicCover d l r).biUnion (fun p ↦ ginibreFinDyadicBlock L p.1 p.2)=
      ginibreCutInterval L l r := by
  ext i
  rw [mem_ginibreCutInterval,← biUnion_ginibreDyadicCover hr,Finset.mem_biUnion,Finset.mem_biUnion]
  simp only [mem_ginibreFinDyadicBlock]

theorem pairwiseDisjoint_ginibreFinDyadicCover (L d l r : ℕ) :
    (ginibreDyadicCover d l r : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun p ↦ ginibreFinDyadicBlock L p.1 p.2) := by
  intro p hp q hq hne
  have h := pairwiseDisjoint_ginibreDyadicCover d l r hp hq hne
  exact Finset.disjoint_left.mpr fun _ hx hx' ↦
    Finset.disjoint_left.mp h (mem_ginibreFinDyadicBlock.mp hx) (mem_ginibreFinDyadicBlock.mp hx')

theorem ginibreDyadicCover_eq_levelUnion (d l r : ℕ) :
    ginibreDyadicCover d l r = (Finset.range (d+1)).biUnion (fun b ↦
      (ginibreDyadicMaximalIndices d b l r).map ⟨Prod.mk b,fun _ _ h ↦ congrArg Prod.snd h⟩) := by
  ext p
  rcases p with ⟨b,j⟩
  rw [mem_ginibreDyadicCover,Finset.mem_biUnion]
  constructor
  · rintro ⟨hb,hj⟩
    exact ⟨b,Finset.mem_range.mpr (Nat.lt_succ_of_le hb),Finset.mem_map.mpr ⟨j,hj,rfl⟩⟩
  · rintro ⟨u,hu,hm⟩
    obtain ⟨v,hv,he⟩ := Finset.mem_map.mp hm
    change (u,v)=(b,j) at he
    cases he
    exact ⟨Nat.le_of_lt_succ (Finset.mem_range.mp hu),hv⟩

theorem pairwiseDisjoint_ginibreDyadicCover_levels (d l r : ℕ) :
    (Finset.range (d+1) : Set ℕ).PairwiseDisjoint (fun b ↦
      (ginibreDyadicMaximalIndices d b l r).map ⟨Prod.mk b,fun _ _ h ↦ congrArg Prod.snd h⟩) := by
  intro b _ c _ hne
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
  obtain ⟨j,_,hj⟩ := Finset.mem_map.mp hy
  exact hne (congrArg Prod.fst (hi.trans hj.symm))

theorem pow_two_clog_le_double {L : ℕ} (hL : 0<L) : 2^(Nat.clog 2 L)≤2*L := by
  by_cases h : L≤1
  · have h' : L=1 := by omega
    subst L
    simp
  · have h' : 1<L := by omega
    have hd : 0<Nat.clog 2 L := by
      by_contra! hz
      have hp : Nat.clog 2 L=0 := by omega
      have ho := Nat.le_pow_clog (by decide : 1<2) L
      rw [hp,pow_zero] at ho
      omega
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1<2) h'
    rw [← Nat.sub_add_cancel (Nat.succ_le_of_lt hd),pow_succ]
    exact (Nat.mul_le_mul_right 2 hp.le).trans_eq (Nat.mul_comm _ _)

end NHBandPoisson
