module

public import NHBandPoisson.PeriodicCutEigenvectorEnvelope
public import NHBandPoisson.PartitionDecoupledMatrix

/-! The ordinary path decomposition removes only bonds incident to
the physical cut collar, including the periodic seam. -/

@[expose] public section

open MeasureTheory
open scoped Fin.NatCast Fin.CommRing Matrix

namespace NHBandPoisson.OpenPathPartition

variable {W L : ℕ} [NeZero L]

noncomputable def periodicCutEdges (P : OpenPathPartition L) : Finset (Fin L) :=
  let last : Fin L := ⟨L-1,by have := NeZero.pos L; omega⟩
  insert last (cyclicLabelBoundary P.blockLeaf)

theorem card_periodicCutEdges_le (P : OpenPathPartition L) :
    P.periodicCutEdges.card≤Fintype.card P.Leaf+1 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right P.card_cyclicLabelBoundary_blockLeaf_le 1)

omit [NeZero L] in
theorem leafIndex_eq_blockLeaf (P : OpenPathPartition L) (x : Site W L) :
    P.leafIndex x=P.blockLeaf x.1 :=
  P.leafIndex_eq_of_block_mem _ x (P.blockLeaf_mem x.1).1 (P.blockLeaf_mem x.1).2

theorem mem_cyclicEdgeCollar_of_adjacent_ne_label (P : OpenPathPartition L)
    {a b : Fin L} (hAdj : Adjacent a b) (hNe : P.blockLeaf a≠P.blockLeaf b) :
    a∈cyclicEdgeCollar P.periodicCutEdges 1 ∧ b∈cyclicEdgeCollar P.periodicCutEdges 1 := by
  have hab := cyclicBlockDistance_le_one_of_adjacent hAdj
  have hba := cyclicBlockDistance_le_one_of_adjacent (adjacent_symm hAdj)
  rcases (adjacent_iff_add_one a b).mp hAdj with rfl | h | h
  · exact (hNe rfl).elim
  · have hE : a∈P.periodicCutEdges := by
      apply Finset.mem_insert_of_mem
      exact mem_cyclicLabelBoundary.mpr (by rw [h]; exact hNe.symm)
    exact ⟨mem_cyclicEdgeCollar.mpr ⟨a,hE,by rw [cyclicBlockDistance_self]; omega⟩,
      mem_cyclicEdgeCollar.mpr ⟨a,hE,hab⟩⟩
  · have hE : b∈P.periodicCutEdges := by
      apply Finset.mem_insert_of_mem
      exact mem_cyclicLabelBoundary.mpr (by rw [h]; exact hNe)
    exact ⟨mem_cyclicEdgeCollar.mpr ⟨b,hE,hba⟩,
      mem_cyclicEdgeCollar.mpr ⟨b,hE,by rw [cyclicBlockDistance_self]; omega⟩⟩

theorem mem_cyclicEdgeCollar_of_wrap (P : OpenPathPartition L)
    {a b : Fin L} (hAdj : Adjacent a b) (hOpen : ¬OpenAdjacent a b) :
    a∈cyclicEdgeCollar P.periodicCutEdges 1 ∧ b∈cyclicEdgeCollar P.periodicCutEdges 1 := by
  have hab := cyclicBlockDistance_le_one_of_adjacent hAdj
  have hba := cyclicBlockDistance_le_one_of_adjacent (adjacent_symm hAdj)
  rcases hAdj with rfl | hab' | hba'
  · exact (hOpen (Or.inl rfl)).elim
  · have ha : a.val+1=L := by
      by_contra! h
      have hz : a.val+1<L := by have := a.isLt; omega
      exact hOpen (Or.inr (Or.inl (by simpa only [Nat.mod_eq_of_lt hz] using hab')))
    have hE : a∈P.periodicCutEdges := by
      apply Finset.mem_insert.mpr
      left
      apply Fin.ext
      change a.val=L-1
      omega
    exact ⟨mem_cyclicEdgeCollar.mpr ⟨a,hE,by rw [cyclicBlockDistance_self]; omega⟩,
      mem_cyclicEdgeCollar.mpr ⟨a,hE,hab⟩⟩
  · have hb : b.val+1=L := by
      by_contra! h
      have hz : b.val+1<L := by have := b.isLt; omega
      exact hOpen (Or.inr (Or.inr (by simpa only [Nat.mod_eq_of_lt hz] using hba')))
    have hE : b∈P.periodicCutEdges := by
      apply Finset.mem_insert.mpr
      left
      apply Fin.ext
      change b.val=L-1
      omega
    exact ⟨mem_cyclicEdgeCollar.mpr ⟨b,hE,hba⟩,
      mem_cyclicEdgeCollar.mpr ⟨b,hE,by rw [cyclicBlockDistance_self]; omega⟩⟩

omit [NeZero L] in
theorem decoupledRing_entry_eq_or_zero (P : OpenPathPartition L) (A : BandMatrix W L)
    (x y : Site W L) :
    P.decoupledMatrix (cutPeriodicWrap A) x y=A x y ∨
      P.decoupledMatrix (cutPeriodicWrap A) x y=0 := by
  classical
  by_cases h : P.leafIndex x=P.leafIndex y
  · rw [P.decoupledMatrix_apply_same_leaf _ h]
    by_cases h' : OpenAdjacent x.1 y.1
    · exact Or.inl (by simp [cutPeriodicWrap,h'])
    · exact Or.inr (by simp [cutPeriodicWrap,h'])
  · exact Or.inr (P.decoupledMatrix_apply_distinct_leaf _ h)

theorem mem_cyclicEdgeCollar_of_decoupledRing_entry_ne (P : OpenPathPartition L) (A : BandMatrix W L)
    (hA : ∀ x y : Site W L,¬Adjacent x.1 y.1 → A x y=0)
    {x y : Site W L} (h : P.decoupledMatrix (cutPeriodicWrap A) x y≠A x y) :
    x.1∈cyclicEdgeCollar P.periodicCutEdges 1 ∧ y.1∈cyclicEdgeCollar P.periodicCutEdges 1 := by
  have hAdj : Adjacent x.1 y.1 := by
    by_contra hn
    rcases P.decoupledRing_entry_eq_or_zero A x y with he | h0
    · exact h he
    · exact h (h0.trans (hA x y hn).symm)
  by_cases hSame : P.leafIndex x=P.leafIndex y
  · rw [P.decoupledMatrix_apply_same_leaf _ hSame] at h
    apply P.mem_cyclicEdgeCollar_of_wrap hAdj
    exact fun hOpen ↦ h (by simp [cutPeriodicWrap,hOpen])
  · apply P.mem_cyclicEdgeCollar_of_adjacent_ne_label hAdj
    simpa only [P.leafIndex_eq_blockLeaf] using hSame

end NHBandPoisson.OpenPathPartition
