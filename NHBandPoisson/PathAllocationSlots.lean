module

public import NHBandPoisson.PathSlotShares

/-! Encode the supported path allocation cells as three nominal slots,
with nonexistent exterior neighbors assigned zero entries. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

def pathNominalColumn (b : Fin (n+1)) (j : Fin 3) : Fin (n+1) :=
  if j=0 then ⟨b.val-1,by have := b.isLt; omega⟩
  else if j=1 then b
  else if h : b.val<n then ⟨b.val+1,by omega⟩ else b

private theorem pathNominalColumn_val_of_mem (b : Fin (n+1)) (j : Fin 3)
    (h : j ∈ openPathSlots b) :
    (pathNominalColumn b j).val = if j=0 then b.val-1 else if j=1 then b.val else b.val+1 := by
  have hs := (Finset.mem_filter.mp h).2
  unfold pathNominalColumn
  split_ifs with h0 h1 hv
  · rfl
  · rfl
  · rfl
  · rcases hs with hs | hs | hs
    · exact (h1 hs).elim
    · exact (h0 hs.1).elim
    · exact (hv hs.2).elim

theorem pathNominalColumn_adjacent (b : Fin (n+1)) (j : Fin 3) (h : j ∈ openPathSlots b) :
    OpenAdjacent b (pathNominalColumn b j) := by
  rcases (Finset.mem_filter.mp h).2 with h | h | h
  · subst j
    exact Or.inl (by simp [pathNominalColumn])
  · obtain ⟨h0,hb⟩ := h
    subst j
    apply Or.inr ∘ Or.inr
    rw [pathNominalColumn_val_of_mem b 0 h]
    simp only [ite_true]
    omega
  · obtain ⟨h2,hb⟩ := h
    subst j
    apply Or.inr ∘ Or.inl
    simp [pathNominalColumn,hb]

theorem pathNominalColumn_injective_onSlots (b : Fin (n+1)) (i j : Fin 3)
    (hi : i ∈ openPathSlots b) (hj : j ∈ openPathSlots b) (h : pathNominalColumn b i=pathNominalColumn b j) : i=j := by
  have hp := congrArg Fin.val h
  rw [pathNominalColumn_val_of_mem b i hi,pathNominalColumn_val_of_mem b j hj] at hp
  have h0 (k : Fin 3) (hk : k ∈ openPathSlots b) (he : k=0) : 0 < b.val := by
    subst k
    simpa [openPathSlots] using hk
  have hone (k : Fin 3) (h1 : k≠0) (h2 : k≠1) : k=2 := by
    apply Fin.ext
    have h1' : k.val ≠ 0 := fun e ↦ h1 (Fin.ext e)
    have h2' : k.val ≠ 1 := fun e ↦ h2 (Fin.ext e)
    have := k.isLt
    simp
    omega
  by_cases hi0 : i=0
  · by_cases hj0 : j=0
    · exact hi0.trans hj0.symm
    · have hb := h0 i hi hi0
      by_cases hj1 : j=1 <;> simp [hi0,hj0,hj1] at hp
      all_goals omega
  · by_cases hj0 : j=0
    · have hb := h0 j hj hj0
      by_cases hi1 : i=1 <;> simp [hi0,hj0,hi1] at hp <;> omega
    · by_cases hi1 : i=1 <;> by_cases hj1 : j=1
      · exact hi1.trans hj1.symm
      · simp [hj0,hi1,hj1] at hp
      · simp [hi0,hi1,hj1] at hp
      · exact (hone i hi0 hi1).trans (hone j hj0 hj1).symm

/-- The available nominal slots enumerate the actual supported columns
of a row, including at either endpoint. -/
noncomputable def pathNominalColumnEquiv (b : Fin (n+1)) :
    ↥(openPathSlots b) ≃ {j : Fin (n+1) // OpenAdjacent b j} := by
  let f (j : ↥(openPathSlots b)) : {j : Fin (n+1) // OpenAdjacent b j} :=
    ⟨pathNominalColumn b j.val,pathNominalColumn_adjacent b j.val j.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j h
    exact Subtype.ext (pathNominalColumn_injective_onSlots b i.val j.val i.property j.property (congrArg Subtype.val h))
  · rintro ⟨j,hj⟩
    rcases hj with hj | hj | hj
    · refine ⟨⟨1,one_mem_openPathSlots b⟩,Subtype.ext ?_⟩
      change pathNominalColumn b 1=j
      simpa [pathNominalColumn] using hj
    · have hb : b.val<n := by have := j.isLt; omega
      refine ⟨⟨2,by simp [openPathSlots,hb]⟩,Subtype.ext (Fin.ext ?_)⟩
      change (pathNominalColumn b 2).val=j.val
      simpa [pathNominalColumn,hb] using hj
    · have hb : 0 < b.val := by omega
      refine ⟨⟨0,by simp [openPathSlots,hb]⟩,Subtype.ext (Fin.ext ?_)⟩
      change (pathNominalColumn b 0).val=j.val
      simp only [pathNominalColumn,ite_true]
      omega

@[simp] theorem pathNominalColumnEquiv_apply_val (b : Fin (n+1)) (j : ↥(openPathSlots b)) :
    (pathNominalColumnEquiv b j).val = pathNominalColumn b j.val := rfl

def pathNominalRow (B : Fin (n+1) → Fin (n+1) → ℕ) (b : Fin (n+1)) (j : Fin 3) : ℕ :=
  if j ∈ openPathSlots b then B b (pathNominalColumn b j) else 0

theorem sum_pathNominalRow (B : Fin (n+1) → Fin (n+1) → ℕ) (b : Fin (n+1))
    (hs : ∀ j, ¬OpenAdjacent b j → B b j=0) : ∑ j, pathNominalRow B b j = ∑ j, B b j := by
  unfold pathNominalRow
  have hF : Finset.univ.filter (fun j ↦ j ∈ openPathSlots b) = openPathSlots b := by ext j; simp
  rw [← Finset.sum_filter,hF, ← Finset.sum_coe_sort]
  change (∑ j : ↥(openPathSlots b), B b (pathNominalColumnEquiv b j).val) = _
  rw [Equiv.sum_comp (pathNominalColumnEquiv b) (fun j ↦ B b j.val)]
  rw [← Finset.sum_subtype (p := OpenAdjacent b) (Finset.univ.filter (OpenAdjacent b)) (fun j ↦ by simp)]
  exact Finset.sum_subset (Finset.subset_univ _) (fun j _ h ↦ hs j (by simpa using h))

theorem prod_factorial_pathNominalRow (B : Fin (n+1) → Fin (n+1) → ℕ) (b : Fin (n+1))
    (hs : ∀ j, ¬OpenAdjacent b j → B b j=0) : ∏ j, (pathNominalRow B b j).factorial = ∏ j, (B b j).factorial := by
  have h (j : Fin 3) : (pathNominalRow B b j).factorial =
      if j ∈ openPathSlots b then (B b (pathNominalColumn b j)).factorial else 1 := by
    unfold pathNominalRow
    split_ifs <;> simp
  simp_rw [h]
  have hF : Finset.univ.filter (fun j ↦ j ∈ openPathSlots b) = openPathSlots b := by ext j; simp
  rw [← Finset.prod_filter,hF, ← Finset.prod_coe_sort]
  change (∏ j : ↥(openPathSlots b), (B b (pathNominalColumnEquiv b j).val).factorial) = _
  rw [Equiv.prod_comp (pathNominalColumnEquiv b) (fun j ↦ (B b j.val).factorial)]
  rw [← Finset.prod_subtype (p := OpenAdjacent b) (Finset.univ.filter (OpenAdjacent b))
    (fun j ↦ by simp) (fun j ↦ (B b j).factorial)]
  apply Finset.prod_subset (Finset.subset_univ _)
  intro j _ h
  rw [hs j (by simpa using h),Nat.factorial_zero]

end NHBandPoisson
