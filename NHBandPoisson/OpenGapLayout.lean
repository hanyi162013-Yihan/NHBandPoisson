module

public import NHBandPoisson.BoxIntervalLaw
public import Mathlib.Algebra.BigOperators.Fin

/-! Interleave kept blocks with consecutive gaps of arbitrary lengths. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {n : ℕ}

def openGapCells (g : Fin (n+1) → ℕ) : ℕ :=
  ∑ b, (g b+1)

def openGapCellSize (g : Fin (n+1) → ℕ) (b : ℕ) : ℕ :=
  if h : b<n+1 then g ⟨b,h⟩+1 else 0

def openGapOffset (g : Fin (n+1) → ℕ) (b : ℕ) : ℕ :=
  ∑ i ∈ Finset.range b, openGapCellSize g i

theorem openGapOffset_zero (g : Fin (n+1) → ℕ) : openGapOffset g 0=0 := by simp [openGapOffset]

theorem openGapOffset_succ (g : Fin (n+1) → ℕ) (b : Fin (n+1)) :
    openGapOffset g (b.val+1)=openGapOffset g b.val+1+g b := by
  unfold openGapOffset
  rw [Finset.sum_range_succ]
  simp only [openGapCellSize,dite_eq_left b.isLt]
  have h : (⟨b.val,b.isLt⟩ : Fin (n+1))=b := Fin.ext rfl
  rw [h]
  omega

theorem openGapOffset_monotone (g : Fin (n+1) → ℕ) : Monotone (openGapOffset g) := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)

theorem openGapOffset_add_one_le {g : Fin (n+1) → ℕ} {a b : ℕ} (hab : a<b) (hb : b≤n+1) :
    openGapOffset g a+1≤openGapOffset g b := by
  let i : Fin (n+1) := ⟨a,by omega⟩
  have ht : openGapOffset g (a+1)=openGapOffset g a+1+g i := openGapOffset_succ g i
  have h := openGapOffset_monotone g (show a+1≤b by omega)
  omega

theorem openGapOffset_total (g : Fin (n+1) → ℕ) :
    openGapOffset g (n+1)=openGapCells g := by
  unfold openGapOffset openGapCells
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro b _
  simp [openGapCellSize,b.isLt]

def openGapCellEquiv (g : Fin (n+1) → ℕ) :
    Fin (n+1) ⊕ (Σ b : Fin (n+1), Fin (g b)) ≃ Σ b : Fin (n+1), Fin (g b+1) where
  toFun := Sum.elim (fun b ↦ ⟨b,0⟩) (fun p ↦ ⟨p.1,p.2.succ⟩)
  invFun p := Fin.cases (.inl p.1) (fun j ↦ .inr ⟨p.1,j⟩) p.2
  left_inv := by
    rintro (b|⟨b,j⟩) <;> rfl
  right_inv := by
    rintro ⟨b,j⟩
    refine Fin.cases ?_ (fun k ↦ ?_) j <;> rfl

def openGapBlockEquiv (g : Fin (n+1) → ℕ) :
    Fin (n+1) ⊕ (Σ b : Fin (n+1), Fin (g b)) ≃ Fin (openGapCells g) :=
  (openGapCellEquiv g).trans finSigmaFinEquiv

def openGapSiteEquiv (W : ℕ) (g : Fin (n+1) → ℕ) :
    Site W (n+1) ⊕ (Σ b : Fin (n+1), Site W (g b)) ≃ Site W (openGapCells g) :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.sigmaProdDistrib (fun b ↦ Fin (g b)) (Fin W)).symm).trans
    (Equiv.sumProdDistrib (Fin (n+1)) (Σ b : Fin (n+1), Fin (g b)) (Fin W)).symm).trans
    ((openGapBlockEquiv g).prodCongr (Equiv.refl _))

def openGapKept (g : Fin (n+1) → ℕ) (b : Fin (n+1)) : Fin (openGapCells g) :=
  openGapBlockEquiv g (Sum.inl b)

def openGapInterior (g : Fin (n+1) → ℕ) (b : Fin (n+1)) (j : Fin (g b)) : Fin (openGapCells g) :=
  openGapBlockEquiv g (Sum.inr ⟨b,j⟩)

theorem finSigmaFinEquiv_gap_apply_val (g : Fin (n+1) → ℕ) (b : Fin (n+1)) (j : Fin (g b+1)) :
    (finSigmaFinEquiv (n := fun b ↦ g b+1) ⟨b,j⟩).val=openGapOffset g b.val+j.val := by
  rw [finSigmaFinEquiv_apply,openGapOffset,← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h : i.val<n+1 := i.isLt.trans b.isLt
  simp only [openGapCellSize,dite_eq_left h]
  rfl

@[simp] theorem openGapKept_val (g : Fin (n+1) → ℕ) (b : Fin (n+1)) :
    (openGapKept g b).val=openGapOffset g b.val := by
  change (finSigmaFinEquiv (n := fun b ↦ g b+1) ⟨b,0⟩).val=_
  rw [finSigmaFinEquiv_gap_apply_val]
  rfl

@[simp] theorem openGapInterior_val (g : Fin (n+1) → ℕ) (b : Fin (n+1)) (j : Fin (g b)) :
    (openGapInterior g b j).val=openGapOffset g b.val+1+j.val := by
  change (finSigmaFinEquiv (n := fun b ↦ g b+1) ⟨b,j.succ⟩).val=_
  rw [finSigmaFinEquiv_gap_apply_val,Fin.val_succ]
  omega

theorem openGapInterior_bound (g : Fin (n+1) → ℕ) (b : Fin (n+1)) :
    openGapOffset g b.val+1+g b≤openGapCells g := by
  rw [← openGapOffset_succ,← openGapOffset_total]
  exact openGapOffset_monotone g (by have := b.isLt; omega)

theorem openGapInterior_eq_interval (g : Fin (n+1) → ℕ) (b : Fin (n+1)) (j : Fin (g b)) :
    openGapInterior g b j = boxIntervalBlockEmbedding (openGapOffset g b.val+1) (openGapInterior_bound g b) j := by
  apply Fin.ext
  rw [openGapInterior_val]
  rfl

end NHBandPoisson
