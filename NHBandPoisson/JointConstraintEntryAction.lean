module

public import NHBandPoisson.JointFullConstraintGram

/-! The supported matrix entries give the two simultaneous line
actions, and the scalar chart pivots are a square submatrix of them. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

def jointSupportedRowIndexEquiv (S : Fin (n+1) → Fin (n+1) → Prop) :
    (Σ i, {j // S i j}) ≃ JointSupportedEntry S where
  toFun p := ⟨(p.1,p.2.val),p.2.property⟩
  invFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

def jointSupportedColumnIndexEquiv (S : Fin (n+1) → Fin (n+1) → Prop) :
    (Σ j, {i // S i j}) ≃ JointSupportedEntry S where
  toFun p := ⟨(p.2.val,p.1),p.2.property⟩
  invFun p := ⟨p.val.2,⟨p.val.1,p.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem jointFullConstraintMatrix_mulVec (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (l r : Fin (n+1) → ℂ) (x : JointSupportedEntry S → ℂ) :
    jointFullConstraintMatrix S l r*ᵥx=
      Sum.elim (jointMatrixOfEntries S x*ᵥr) (l ᵥ*jointMatrixOfEntries S x) := by
  funext i
  cases i with
  | inl i =>
    let G (p : JointSupportedEntry S) := (if p.val.1=i then r p.val.2 else 0)*x p
    change (∑ p,G p)=(jointMatrixOfEntries S x*ᵥr) i
    rw [← (jointSupportedRowIndexEquiv S).sum_comp G,Fintype.sum_sigma]
    have hI (k : Fin (n+1)) : (∑ j : {j // S k j}, G (jointSupportedRowIndexEquiv S ⟨k,j⟩))=
        if k=i then ∑ j : {j // S i j}, r j.val*x ⟨(i,j.val),j.property⟩ else 0 := by
      by_cases h : k=i
      · subst k
        simp [G,jointSupportedRowIndexEquiv]
      · simp [G,jointSupportedRowIndexEquiv,h]
    simp only [hI,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    let F (j : Fin (n+1)) := (jointMatrixOfEntries S x) i j*r j
    have hf : ∑ j : {j // S i j}, r j.val*x ⟨(i,j.val),j.property⟩=
        ∑ j : {j // S i j}, F j.val := by
      apply Finset.sum_congr rfl
      intro j _
      simp [F,jointMatrixOfEntries,j.property,mul_comm]
    rw [hf]
    change (∑ j : {j // S i j}, F j.val)=∑ j,F j
    rw [← Finset.subtype_univ,Finset.sum_subtype_eq_sum_filter]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j _ hj
    have hs : ¬S i j := fun hs ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
    simp [F,jointMatrixOfEntries,hs]
  | inr j =>
    let G (p : JointSupportedEntry S) := (if p.val.2=j then l p.val.1 else 0)*x p
    change (∑ p,G p)=(l ᵥ*jointMatrixOfEntries S x) j
    rw [← (jointSupportedColumnIndexEquiv S).sum_comp G,Fintype.sum_sigma]
    have hJ (k : Fin (n+1)) : (∑ i : {i // S i k}, G (jointSupportedColumnIndexEquiv S ⟨k,i⟩))=
        if k=j then ∑ i : {i // S i j}, l i.val*x ⟨(i.val,j),i.property⟩ else 0 := by
      by_cases h : k=j
      · subst k
        simp [G,jointSupportedColumnIndexEquiv]
      · simp [G,jointSupportedColumnIndexEquiv,h]
    simp only [hJ,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    let F (i : Fin (n+1)) := l i*(jointMatrixOfEntries S x) i j
    have hf : ∑ i : {i // S i j}, l i.val*x ⟨(i.val,j),i.property⟩=
        ∑ i : {i // S i j}, F i.val := by
      apply Finset.sum_congr rfl
      intro i _
      simp [F,jointMatrixOfEntries,i.property]
    rw [hf]
    change (∑ i : {i // S i j}, F i.val)=∑ i,F i
    rw [← Finset.subtype_univ,Finset.sum_subtype_eq_sum_filter]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hs : ¬S i j := fun hs ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩)
    simp [F,jointMatrixOfEntries,hs]

abbrev JointTrimmedActionIndex (n : ℕ) := Fin (n+1) ⊕ Fin n

def jointPivotVectorEquiv (n : ℕ) :
    (JointTrimmedActionIndex n → ℂ) ≃ₗ[ℂ] JointPathPivotCoordinates ℂ n where
  toFun x := (x ∘ Sum.inl,x ∘ Sum.inr)
  invFun p := Sum.elim p.1 p.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem jointTrimmedConstraintMatrix_mulVec (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (l r : Fin (n+1) → ℂ) (x : JointSupportedEntry S → ℂ) :
    jointPivotVectorEquiv n (jointTrimmedConstraintMatrix S l r*ᵥx)=
      jointPathReducedAction l r (jointMatrixOfEntries S x) := by
  have h :
      jointTrimmedConstraintMatrix S l r*ᵥx=(jointFullConstraintMatrix S l r*ᵥx) ∘ jointTrimmedConstraintIndex n :=
    rfl
  rw [h,jointFullConstraintMatrix_mulVec]
  rfl

end NHBandPoisson
