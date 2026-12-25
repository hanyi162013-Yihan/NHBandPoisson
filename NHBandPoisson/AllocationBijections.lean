module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Sum

/-! Counting labeled assignments with prescribed allocation table cells. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

abbrev LabelPreservingEquiv {R C L : Type*} (r : R → L) (c : C → L) :=
  {e : R ≃ C // ∀ x, c (e x) = r x}

/-- A label-preserving bijection is an independent choice of a bijection
on each of its fibers. -/
def labelPreservingEquivFibers {R C L : Type*} (r : R → L) (c : C → L) :
    LabelPreservingEquiv r c ≃ (∀ l : L, {x // r x = l} ≃ {x // c x = l}) where
  toFun e l := e.val.subtypeEquiv (fun x ↦ by rw [e.property x])
  invFun f := ⟨(Equiv.sigmaFiberEquiv r).symm.trans ((Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv c)),
    fun x ↦ (f (r x) ⟨x,rfl⟩).property⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    rfl
  right_inv f := by
    funext l
    apply Equiv.ext
    rintro ⟨x,hx⟩
    subst l
    rfl

theorem card_labelPreservingEquiv {R C L : Type*}
    [Fintype R] [Fintype C] [Fintype L] [DecidableEq R] [DecidableEq C] [DecidableEq L]
    (r : R → L) (c : C → L)
    (h : ∀ l : L, Fintype.card {x // r x = l} = Fintype.card {x // c x = l}) :
    Fintype.card (LabelPreservingEquiv r c) = ∏ l : L, (Fintype.card {x // r x = l}).factorial := by
  rw [Fintype.card_congr (labelPreservingEquivFibers r c), Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro l _
  exact Fintype.card_equiv (Fintype.equivOfCardEq (h l))

abbrev AllocationCell {L M : Type*} (B : L → M → ℕ) :=
  Σ p : L × M, Fin (B p.1 p.2)

def allocationCellRow {L M : Type*} {B : L → M → ℕ} (a : AllocationCell B) : L := a.1.1

def allocationCellCol {L M : Type*} {B : L → M → ℕ} (a : AllocationCell B) : M := a.1.2

/-- The joint fiber contains exactly the labels assigned to one table cell. -/
def allocationCellJointFiberEquiv {L M : Type*} (B : L → M → ℕ) (p : L × M) :
    {a : AllocationCell B // a.1 = p} ≃ Fin (B p.1 p.2) where
  toFun a := a.property ▸ a.val.2
  invFun j := ⟨⟨p,j⟩,rfl⟩
  left_inv := by rintro ⟨⟨p',j⟩,h⟩; cases h; rfl
  right_inv _ := rfl

def allocationCellRowFiberEquiv {L M : Type*} (B : L → M → ℕ) (l : L) :
    {a : AllocationCell B // allocationCellRow a = l} ≃ Σ j : M, Fin (B l j) where
  toFun a := by
    obtain ⟨⟨⟨l',j⟩,v⟩,h⟩ := a
    change l'=l at h
    subst l'
    exact ⟨j,v⟩
  invFun a := ⟨⟨(l,a.1),a.2⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨l',j⟩,v⟩,h⟩
    change l'=l at h
    subst l'
    rfl
  right_inv := by rintro ⟨j,v⟩; rfl

def allocationCellColFiberEquiv {L M : Type*} (B : L → M → ℕ) (j : M) :
    {a : AllocationCell B // allocationCellCol a = j} ≃ Σ l : L, Fin (B l j) where
  toFun a := by
    obtain ⟨⟨⟨l,j'⟩,v⟩,h⟩ := a
    change j'=j at h
    subst j'
    exact ⟨l,v⟩
  invFun a := ⟨⟨(a.1,j),a.2⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨l,j'⟩,v⟩,h⟩
    change j'=j at h
    subst j'
    rfl
  right_inv := by rintro ⟨l,v⟩; rfl

theorem card_allocationCellJointFiber {L M : Type*} [Fintype L] [Fintype M]
    [DecidableEq L] [DecidableEq M] (B : L → M → ℕ) (p : L × M) :
    Fintype.card {a : AllocationCell B // a.1 = p} = B p.1 p.2 := by
  rw [Fintype.card_congr (allocationCellJointFiberEquiv B p), Fintype.card_fin]

theorem card_allocationCellRowFiber {L M : Type*} [Fintype L] [Fintype M]
    [DecidableEq L] (B : L → M → ℕ) (l : L) :
    Fintype.card {a : AllocationCell B // allocationCellRow a = l} = ∑ j, B l j := by
  rw [Fintype.card_congr (allocationCellRowFiberEquiv B l), Fintype.card_sigma]
  simp only [Fintype.card_fin]

theorem card_allocationCellColFiber {L M : Type*} [Fintype L] [Fintype M]
    [DecidableEq M] (B : L → M → ℕ) (j : M) :
    Fintype.card {a : AllocationCell B // allocationCellCol a = j} = ∑ l, B l j := by
  rw [Fintype.card_congr (allocationCellColFiberEquiv B j), Fintype.card_sigma]
  simp only [Fintype.card_fin]

section Table

variable {R C L M : Type*}
variable [Fintype R] [Fintype C] [Fintype L] [Fintype M]
variable [DecidableEq R] [DecidableEq C] [DecidableEq L] [DecidableEq M]

abbrev BijectionWithAllocationTable (r : R → L) (c : C → M) (B : L → M → ℕ) :=
  {f : R ≃ C // ∀ p : L × M, Fintype.card {x : R // (r x,c (f x)) = p} = B p.1 p.2}

abbrev RealizedAllocationPair (r : R → L) (c : C → M) (B : L → M → ℕ) :=
  {p : (R ≃ C) × (AllocationCell B ≃ R) //
    ∀ a : AllocationCell B, (r (p.2 a),c (p.1 (p.2 a))) = a.1}

/-- Pair a row labeling with a column labeling of the same abstract
cells to obtain a bijection and a labeled realization of every cell. -/
def pairLabelPreservingEquiv (r : R → L) (c : C → M) (B : L → M → ℕ) :
    (LabelPreservingEquiv (allocationCellRow (B := B)) r ×
      LabelPreservingEquiv (allocationCellCol (B := B)) c) ≃ RealizedAllocationPair r c B where
  toFun p :=
    ⟨(p.1.val.symm.trans p.2.val,p.1.val), fun a ↦ by
      apply Prod.ext
      · exact p.1.property a
      · change c (p.2.val (p.1.val.symm (p.1.val a))) = a.1.2
        rw [Equiv.symm_apply_apply]
        exact p.2.property a⟩
  invFun p :=
    (⟨p.val.2,fun a ↦ congrArg Prod.fst (p.property a)⟩,
      ⟨p.val.2.trans p.val.1,fun a ↦ congrArg Prod.snd (p.property a)⟩)
  left_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Equiv.ext
      intro a
      change p.2.val (p.1.val.symm (p.1.val a)) = p.2.val a
      rw [Equiv.symm_apply_apply]
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · apply Equiv.ext
      intro x
      change p.val.1 (p.val.2 (p.val.2.symm x)) = p.val.1 x
      rw [Equiv.apply_symm_apply]
    · rfl

omit [Fintype C] [DecidableEq R] [DecidableEq C] in

theorem realizedAllocationPair_card_joint (r : R → L) (c : C → M) (B : L → M → ℕ)
    (p : RealizedAllocationPair r c B) (l : L × M) :
    Fintype.card {x : R // (r x,c (p.val.1 x)) = l} = B l.1 l.2 := by
  let e := p.val.2.subtypeEquiv (p := fun a : AllocationCell B ↦ a.1=l)
    (q := fun x : R ↦ (r x,c (p.val.1 x))=l) (fun a ↦ by rw [p.property a])
  rw [← Fintype.card_congr e, card_allocationCellJointFiber]

/-- Forgetting the internal labels leaves the allocation table and the
independent bijections within its joint fibers. -/
def realizedAllocationEquivSigma (r : R → L) (c : C → M) (B : L → M → ℕ) :
    RealizedAllocationPair r c B ≃
      Σ f : BijectionWithAllocationTable r c B,
        LabelPreservingEquiv (fun a : AllocationCell B ↦ a.1) (fun x : R ↦ (r x,c (f.val x))) where
  toFun p := ⟨⟨p.val.1,realizedAllocationPair_card_joint r c B p⟩,⟨p.val.2,p.property⟩⟩
  invFun p := ⟨(p.1.val,p.2.val),p.2.property⟩
  left_inv _ := rfl
  right_inv p := by cases p; rfl

/-- The exact factorial count for transverse assignments with fixed row
and column margins. Multiplying by the cell factorials avoids division in
the natural-number statement. -/
theorem card_bijectionWithAllocationTable (r : R → L) (c : C → M) (B : L → M → ℕ)
    (hr : ∀ l, ∑ j, B l j = Fintype.card {x // r x = l})
    (hc : ∀ j, ∑ l, B l j = Fintype.card {x // c x = j}) :
    Fintype.card (BijectionWithAllocationTable r c B) *
      (∏ p : L × M, (B p.1 p.2).factorial) =
      (∏ l : L, (Fintype.card {x // r x = l}).factorial) *
        ∏ j : M, (Fintype.card {x // c x = j}).factorial := by
  have hRow := card_labelPreservingEquiv (allocationCellRow (B := B)) r
    (fun l ↦ (card_allocationCellRowFiber B l).trans (hr l))
  simp_rw [card_allocationCellRowFiber,hr] at hRow
  have hCol := card_labelPreservingEquiv (allocationCellCol (B := B)) c
    (fun j ↦ (card_allocationCellColFiber B j).trans (hc j))
  simp_rw [card_allocationCellColFiber,hc] at hCol
  have hFine (f : BijectionWithAllocationTable r c B) :
      Fintype.card (LabelPreservingEquiv (fun a : AllocationCell B ↦ a.1)
        (fun x : R ↦ (r x,c (f.val x)))) = ∏ p : L × M, (B p.1 p.2).factorial := by
    rw [card_labelPreservingEquiv _ _ (fun p ↦ (card_allocationCellJointFiber B p).trans (f.property p).symm)]
    simp_rw [card_allocationCellJointFiber]
  have h := Fintype.card_congr ((pairLabelPreservingEquiv r c B).trans (realizedAllocationEquivSigma r c B))
  rw [Fintype.card_prod,hRow,hCol,Fintype.card_sigma] at h
  simp_rw [hFine,Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul] at h
  exact h.symm

end Table

end NHBandPoisson
