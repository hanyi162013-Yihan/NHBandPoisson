module

public import NHBandPoisson.OpenGapLayout

/-! The physical adjacency relations of the interleaved gap layout. -/

@[expose] public section

namespace NHBandPoisson

variable {n : ℕ}

theorem openAdjacent_comm {l : ℕ} {i j : Fin l} : OpenAdjacent i j ↔ OpenAdjacent j i := by
  unfold OpenAdjacent
  exact or_congr eq_comm or_comm

theorem openGapKept_injective (g : Fin (n+1) → ℕ) : Function.Injective (openGapKept g) := by
  intro i j h
  exact Sum.inl.inj ((openGapBlockEquiv g).injective h)

theorem openGapKept_ne_interior (g : Fin (n+1) → ℕ) (b a : Fin (n+1)) (j : Fin (g a)) :
    openGapKept g b≠openGapInterior g a j := by
  intro h
  cases (openGapBlockEquiv g).injective h

theorem openAdjacent_gapInterior_of_different (g : Fin (n+1) → ℕ) (a b : Fin (n+1))
    (hab : a≠b) (i : Fin (g a)) (j : Fin (g b)) :
    ¬OpenAdjacent (openGapInterior g a i) (openGapInterior g b j) := by
  have hFor (a b : Fin (n+1)) (h : a.val<b.val) (i : Fin (g a)) (j : Fin (g b)) :
      (openGapInterior g a i).val+1<(openGapInterior g b j).val := by
    rw [openGapInterior_val,openGapInterior_val]
    have hOff := openGapOffset_monotone g (show a.val+1≤b.val by omega)
    rw [openGapOffset_succ] at hOff
    have := i.isLt
    omega
  rcases lt_or_gt_of_ne (fun h ↦ hab (Fin.ext h) : a.val≠b.val) with h | h
  · have hlt := hFor a b h i j
    rintro (he | he | he)
    · have hh := congrArg Fin.val he
      omega
    · omega
    · omega
  · rw [openAdjacent_comm]
    have hlt := hFor b a h j i
    rintro (he | he | he)
    · have hh := congrArg Fin.val he
      omega
    · omega
    · omega

/-- A kept block only meets the first site of its following gap or the
last site of its preceding gap. -/
theorem openAdjacent_gapKept_interior_iff (g : Fin (n+1) → ℕ) (b a : Fin (n+1)) (j : Fin (g a)) :
    OpenAdjacent (openGapKept g b) (openGapInterior g a j) ↔
      (b=a ∧ j.val=0) ∨ (b.val=a.val+1 ∧ j.val+1=g a) := by
  have hN : openGapKept g b≠openGapInterior g a j := openGapKept_ne_interior g b a j
  unfold OpenAdjacent
  simp only [hN,false_or,openGapKept_val,openGapInterior_val]
  rcases lt_trichotomy b.val a.val with h | h | h
  · have hL := openGapOffset_add_one_le (g := g) h (Nat.le_of_lt a.isLt)
    have hB : b≠a := by intro h'; subst b; omega
    simp only [hB,false_and,false_or]
    omega
  · have hB : b=a := Fin.ext h
    subst b
    simp only [true_and]
    omega
  · have hB : b≠a := by intro h'; subst b; omega
    simp only [hB,false_and,false_or]
    rcases eq_or_lt_of_le (show a.val+1≤b.val by omega) with hEq | hLt
    · rw [← hEq,openGapOffset_succ]
      have := j.isLt
      omega
    · have hL := openGapOffset_add_one_le (g := g) hLt (Nat.le_of_lt b.isLt)
      rw [openGapOffset_succ] at hL
      have := j.isLt
      omega

theorem openGapOffset_adjacent_iff (g : Fin (n+1) → ℕ) (a b : Fin (n+1)) :
    openGapOffset g a.val+1=openGapOffset g b.val ↔ b.val=a.val+1 ∧ g a=0 := by
  by_cases hEq : b.val=a.val+1
  · rw [hEq,openGapOffset_succ]
    omega
  · have hNo : openGapOffset g a.val+1≠openGapOffset g b.val := by
      by_cases h : b.val≤a.val
      · have hL := openGapOffset_monotone g h
        omega
      · have h' : a.val+1<b.val := by omega
        have hU := openGapOffset_add_one_le (g := g) h' (Nat.le_of_lt b.isLt)
        rw [openGapOffset_succ] at hU
        omega
    simp [hEq,hNo]

/-- Kept vertices only have a direct bond when the intervening gap is
empty. The effective Schur matrix adds the nonempty-gap bonds. -/
theorem openAdjacent_gapKept_iff (g : Fin (n+1) → ℕ) (a b : Fin (n+1)) :
    OpenAdjacent (openGapKept g a) (openGapKept g b) ↔
      a=b ∨ (b.val=a.val+1 ∧ g a=0) ∨ (a.val=b.val+1 ∧ g b=0) := by
  unfold OpenAdjacent
  rw [(openGapKept_injective g).eq_iff]
  simp only [openGapKept_val,openGapOffset_adjacent_iff]

@[simp] theorem openGapKept_zero (g : Fin (n+1) → ℕ) :
    openGapKept g 0=⟨0,by exact Nat.zero_lt_of_lt (openGapKept g 0).isLt⟩ := by
  apply Fin.ext
  rw [openGapKept_val,Fin.val_zero,openGapOffset_zero]

theorem openGapKept_last (g : Fin (n+1) → ℕ) (hg : g (Fin.last n)=0) :
    (openGapKept g (Fin.last n)).val+1=openGapCells g := by
  have h := openGapOffset_succ g (Fin.last n)
  rw [hg,add_zero,Fin.val_last,openGapOffset_total] at h
  rw [openGapKept_val,Fin.val_last]
  exact h.symm

end NHBandPoisson
