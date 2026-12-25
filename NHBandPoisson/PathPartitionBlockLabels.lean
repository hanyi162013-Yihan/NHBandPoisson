module

public import NHBandPoisson.PathPartitionIntervals
public import NHBandPoisson.CyclicLabelCollar

/-! The consecutive path pieces partition the blocks exactly. Each
cyclic label change is charged to a distinct path endpoint. -/

@[expose] public section

open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.OpenPathPartition

variable {L : ℕ}

theorem exists_leaf_at_block (P : OpenPathPartition L) (b : Fin L) :
    ∃ i : P.Leaf,P.leafStart i≤b.val ∧ b.val<P.leafStart i+P.leafLength i := by
  induction P with
  | single L =>
    refine ⟨(),?_⟩
    exact ⟨Nat.zero_le _,by simpa only [leafStart,leafLength,zero_add] using b.isLt⟩
  | @split M K P ih =>
    by_cases hb : b.val<M
    · exact ⟨Sum.inl (),Nat.zero_le _,by simpa only [leafStart,leafLength,zero_add] using hb⟩
    · let c : Fin K := ⟨b.val-M,by have := b.isLt; omega⟩
      obtain ⟨i,hi,hi'⟩ := ih c
      refine ⟨Sum.inr i,?_⟩
      change M+P.leafStart i≤b.val ∧ b.val<M+P.leafStart i+P.leafLength i
      change P.leafStart i≤b.val-M at hi
      change b.val-M<P.leafStart i+P.leafLength i at hi'
      omega

theorem eq_leaf_of_block_mem (P : OpenPathPartition L) {b : Fin L} {i j : P.Leaf}
    (hi : P.leafStart i≤b.val ∧ b.val<P.leafStart i+P.leafLength i)
    (hj : P.leafStart j≤b.val ∧ b.val<P.leafStart j+P.leafLength j) : i=j := by
  by_contra h
  rcases P.disjoint_leafIntervals h with h | h <;> omega

noncomputable def blockLeaf (P : OpenPathPartition L) (b : Fin L) : P.Leaf :=
  Classical.choose (P.exists_leaf_at_block b)

theorem blockLeaf_mem (P : OpenPathPartition L) (b : Fin L) :
    P.leafStart (P.blockLeaf b)≤b.val ∧ b.val<P.leafStart (P.blockLeaf b)+P.leafLength (P.blockLeaf b) :=
  Classical.choose_spec (P.exists_leaf_at_block b)

theorem blockLeaf_eq_iff (P : OpenPathPartition L) (b : Fin L) (i : P.Leaf) :
    P.blockLeaf b=i ↔ P.leafStart i≤b.val ∧ b.val<P.leafStart i+P.leafLength i :=
  ⟨fun h ↦ h ▸ P.blockLeaf_mem b,fun h ↦ P.eq_leaf_of_block_mem (P.blockLeaf_mem b) h⟩

def leafBlocks (P : OpenPathPartition L) (i : P.Leaf) : Finset (Fin L) :=
  Finset.univ.filter (fun b ↦ P.leafStart i≤b.val ∧ b.val<P.leafStart i+P.leafLength i)

theorem mem_leafBlocks_iff_blockLeaf_eq (P : OpenPathPartition L) (i : P.Leaf) (b : Fin L) :
    b∈P.leafBlocks i ↔ P.blockLeaf b=i := by
  rw [P.blockLeaf_eq_iff]
  simp [leafBlocks]

theorem card_leafBlocks (P : OpenPathPartition L) (i : P.Leaf) :
    (P.leafBlocks i).card=P.leafLength i := by
  classical
  let e (j : Fin (P.leafLength i)) : Fin L :=
    ⟨P.leafStart i+j.val,(Nat.add_lt_add_left j.isLt _).trans_le (P.leafStart_add_leafLength_le i)⟩
  have hInject : Function.Injective e := by
    intro j k h
    obtain h := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel h)
  have hImage : P.leafBlocks i=Finset.univ.image e := by
    ext b
    simp only [leafBlocks,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · intro h
      refine ⟨⟨b.val-P.leafStart i,by omega⟩,?_⟩
      apply Fin.ext
      change P.leafStart i+(b.val-P.leafStart i)=b.val
      omega
    · rintro ⟨j,rfl⟩
      exact ⟨Nat.le_add_right _ _,Nat.add_lt_add_left j.isLt _⟩
  rw [hImage,Finset.card_image_of_injective _ hInject,Finset.card_univ,Fintype.card_fin]

theorem blockLeaf_end_of_boundary [NeZero L] (P : OpenPathPartition L) (b : Fin L)
    (hb : b∈cyclicLabelBoundary P.blockLeaf) :
    b.val+1=P.leafStart (P.blockLeaf b)+P.leafLength (P.blockLeaf b) := by
  have h := P.blockLeaf_mem b
  have hLe : b.val+1≤P.leafStart (P.blockLeaf b)+P.leafLength (P.blockLeaf b) := by omega
  apply le_antisymm hLe
  by_contra! hLt
  have hLtL : b.val+1<L := hLt.trans_le (P.leafStart_add_leafLength_le (P.blockLeaf b))
  have hNext : (b+1).val=b.val+1 := by
    rw [Fin.val_add,Fin.val_one',Nat.add_mod_mod,Nat.mod_eq_of_lt hLtL]
  exact (mem_cyclicLabelBoundary.mp hb) ((P.blockLeaf_eq_iff _ _).mpr
    ⟨by rw [hNext]; omega,by rwa [hNext]⟩)

theorem card_cyclicLabelBoundary_blockLeaf_le [NeZero L] (P : OpenPathPartition L) :
    (cyclicLabelBoundary P.blockLeaf).card≤Fintype.card P.Leaf := by
  classical
  rw [← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun b : cyclicLabelBoundary P.blockLeaf ↦ P.blockLeaf b.val)
  intro b c h
  apply Subtype.ext
  apply Fin.ext
  have hb := P.blockLeaf_end_of_boundary b.val b.property
  have hc := P.blockLeaf_end_of_boundary c.val c.property
  change P.blockLeaf b.val=P.blockLeaf c.val at h
  rw [h] at hb
  omega

end NHBandPoisson.OpenPathPartition
