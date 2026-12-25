module

public import NHBandPoisson.JointConstraintEntryAction

/-! Solve the joint constraint over the free entries and identify the
Gram factors for the resulting kernel graph. -/

@[expose] public section

open scoped BigOperators Matrix ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

def jointTrimmedPivotMatrix (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ) :
    Matrix (JointTrimmedActionIndex n) (JointTrimmedActionIndex n) ℂ :=
  (jointTrimmedConstraintMatrix S l r).submatrix id (jointSplitIndexEquiv S hS ∘ Sum.inl)

def jointTrimmedFreeMatrix (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ) :
    Matrix (JointTrimmedActionIndex n) (JointOffPivotEntry S) ℂ :=
  (jointTrimmedConstraintMatrix S l r).submatrix id (jointSplitIndexEquiv S hS ∘ Sum.inr)

theorem jointMatrixOfEntries_pivots (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (x : JointTrimmedActionIndex n → ℂ) :
    jointMatrixOfEntries S (Sum.elim x (0:JointOffPivotEntry S → ℂ) ∘ (jointSplitIndexEquiv S hS).symm)=
      jointPathPivotMatrix (jointPivotVectorEquiv n x) := by
  let e := jointSplitIndexEquiv S hS
  ext i j
  by_cases hd : i=j
  · subst j
    have hD : S i i := hS i i (Or.inl rfl)
    change (if h : S i i then (Sum.elim x 0 ∘ e.symm) ⟨(i,i),h⟩ else 0)=_
    rw [dite_eq_left hD]
    have hE : e (.inl (.inl i))=⟨(i,i),hD⟩ := rfl
    rw [← hE,Function.comp_apply,Equiv.symm_apply_apply]
    simp [jointPathPivotMatrix,jointPivotVectorEquiv] <;> rfl
  · by_cases hf : i.val+1=j.val
    · let k : Fin n := ⟨i.val,by have := j.isLt; omega⟩
      have hi : k.castSucc=i := Fin.ext rfl
      have hj : k.succ=j := Fin.ext hf
      have hF : S i j := hS i j (Or.inr hf)
      change (if h : S i j then (Sum.elim x 0 ∘ e.symm) ⟨(i,j),h⟩ else 0)=_
      rw [dite_eq_left hF]
      have hE : e (.inl (.inr k))=⟨(i,j),hF⟩ := Subtype.ext (Prod.ext hi hj)
      rw [← hE,Function.comp_apply,Equiv.symm_apply_apply]
      simp [jointPathPivotMatrix,jointPivotVectorEquiv,hd,hf,k] <;> rfl
    · by_cases hs : S i j
      · let p : JointOffPivotEntry S := ⟨(i,j),⟨hs,fun h ↦ h.elim hd hf⟩⟩
        change (if h : S i j then (Sum.elim x 0 ∘ e.symm) ⟨(i,j),h⟩ else 0)=_
        rw [dite_eq_left hs]
        have hE : e (.inr p)=⟨(i,j),hs⟩ := rfl
        rw [← hE,Function.comp_apply,Equiv.symm_apply_apply]
        simp [jointPathPivotMatrix,hd,hf]
      · simp [jointMatrixOfEntries,jointPathPivotMatrix,hd,hf,hs]

set_option maxHeartbeats 1400000 in
theorem jointTrimmedPivotMatrix_mulVec (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) (x : JointTrimmedActionIndex n → ℂ) :
    (jointPivotVectorEquiv n) (jointTrimmedPivotMatrix S hS l r*ᵥx)=
      jointPathPivotAction l r hl hr ((jointPivotVectorEquiv n) x) := by
  let e := jointSplitIndexEquiv S hS
  let v : ((Fin (n+1) ⊕ Fin n) ⊕ JointOffPivotEntry S) → ℂ := Sum.elim x 0
  let C := jointTrimmedConstraintMatrix S l r
  have h : C*ᵥ(v ∘ e.symm)=jointTrimmedPivotMatrix S hS l r*ᵥx := by
    change ((C*ᵥ(v ∘ e.symm)) ∘ id)=_
    rw [← Matrix.submatrix_mulVec_equiv C v id e]
    funext i
    rw [Matrix.mulVec_apply,Matrix.mulVec_apply]
    simp only [dotProduct,Fintype.sum_sum_type,Matrix.submatrix_apply,Function.comp_apply,id_eq,
      v,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero,
      jointTrimmedPivotMatrix,e,Matrix.row,C]
  rw [← h,jointTrimmedConstraintMatrix_mulVec,jointMatrixOfEntries_pivots,
    jointPathReducedAction_pivotMatrix _ _ hl hr]

theorem det_jointTrimmedPivotMatrix (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) :
    (jointTrimmedPivotMatrix S hS l r).det=LinearMap.det (jointPathPivotAction l r hl hr).toLinearMap := by
  let e := jointPivotVectorEquiv n
  let T := jointPathPivotAction l r hl hr
  let P := jointTrimmedPivotMatrix S hS l r
  have h : P.mulVecLin=e.symm.toLinearMap.comp (T.toLinearMap.comp e.toLinearMap) := by
    apply LinearMap.ext
    intro x
    apply e.injective
    change e (P*ᵥx)=e (e.symm (T (e x)))
    rw [LinearEquiv.apply_symm_apply,jointTrimmedPivotMatrix_mulVec S hS l r hl hr]
  calc
    P.det=LinearMap.det P.mulVecLin := (LinearMap.det_toLin' P).symm
    _=LinearMap.det T.toLinearMap := by rw [h]; exact LinearMap.det_conj _ e.symm

noncomputable def jointConstraintGraphCoefficients (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ) :
    Matrix (JointTrimmedActionIndex n) (JointOffPivotEntry S) ℂ :=
  (jointTrimmedPivotMatrix S hS l r)⁻¹*jointTrimmedFreeMatrix S hS l r

theorem jointTrimmedConstraintMatrix_permute (S : Fin (n+1) → Fin (n+1) → Prop)
    (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ) :
    (jointTrimmedConstraintMatrix S l r).submatrix id (jointSplitIndexEquiv S hS)=
      constraintPivotMatrix (jointTrimmedPivotMatrix S hS l r) (jointTrimmedFreeMatrix S hS l r) := by
  ext i j
  cases j <;> rfl

theorem det_jointTrimmedConstraintGram_eq_pivot_sq_mul_kernelGram
    (S : Fin (n+1) → Fin (n+1) → Prop) [DecidableRel S]
    (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) :
    let B := constraintKernelGraph (jointConstraintGraphCoefficients S hS l r)
    (jointTrimmedConstraintMatrix S l r*(jointTrimmedConstraintMatrix S l r)ᴴ).det=
      ((‖LinearMap.det (jointPathPivotAction l r hl hr).toLinearMap‖^2:ℝ):ℂ)*(Bᴴ*B).det := by
  intro B
  let C := jointTrimmedConstraintMatrix S l r
  let e := jointSplitIndexEquiv S hS
  let P := jointTrimmedPivotMatrix S hS l r
  let Q := jointTrimmedFreeMatrix S hS l r
  let F := jointConstraintGraphCoefficients S hS l r
  have hP : IsUnit P.det := by
    rw [det_jointTrimmedPivotMatrix S hS l r hl hr]
    let T := jointPathPivotAction l r hl hr
    exact LinearEquiv.isUnit_det' T
  have hQ : Q=P*F := by
    change _=P*(P⁻¹*Q)
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hP,Matrix.one_mul]
  have hG : C*Cᴴ=(C.submatrix id e)*(C.submatrix id e)ᴴ := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
    exact (e.sum_comp (fun k ↦ C i k*star (C j k))).symm
  change (C*Cᴴ).det=_
  rw [hG,show C.submatrix id e=constraintPivotMatrix P Q from jointTrimmedConstraintMatrix_permute S hS l r,
    hQ,det_constraintGram_eq_pivot_sq_mul_kernelGram,det_jointTrimmedPivotMatrix S hS l r hl hr]

end NHBandPoisson
