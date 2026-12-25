module

public import NHBandPoisson.JointConstraintPivotGraph
public import NHBandPoisson.ComplexKernelProjection

/-! The free graph parametrizes precisely the simultaneous kernel
of the supported left and right actions. -/

@[expose] public section

open scoped Matrix BigOperators ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ}

noncomputable def jointConstraintGraphMatrix (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ) :
    Matrix (JointSupportedEntry S) (JointOffPivotEntry S) ℂ :=
  (constraintKernelGraph (jointConstraintGraphCoefficients S hS l r)).submatrix
    (jointSplitIndexEquiv S hS).symm id

theorem jointConstraintGraph_gram_det_ne_zero (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ) :
    let B := jointConstraintGraphMatrix S hS l r
    (Bᴴ*B).det≠0 := by
  intro B
  let e := jointSplitIndexEquiv S hS
  let b := constraintKernelGraph (jointConstraintGraphCoefficients S hS l r)
  have h : Bᴴ*B=bᴴ*b := by
    ext i j
    simp only [B,jointConstraintGraphMatrix,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]
    exact e.symm.sum_comp (fun k ↦ star (b k i)*b k j)
  rw [h]
  exact det_constraintKernelGraph_gram_ne_zero _

theorem jointTrimmedConstraintMatrix_mulVec_split (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (v : JointSupportedEntry S → ℂ) :
    let e := jointSplitIndexEquiv S hS
    jointTrimmedConstraintMatrix S l r*ᵥv=
      jointTrimmedPivotMatrix S hS l r*ᵥ(v ∘ e ∘ Sum.inl)+
      jointTrimmedFreeMatrix S hS l r*ᵥ(v ∘ e ∘ Sum.inr) := by
  intro e
  let C := jointTrimmedConstraintMatrix S l r
  have hv : ((v ∘ e) ∘ e.symm)=v := by funext p; simp
  have hLift : C.submatrix id e*ᵥ(v ∘ e)=C*ᵥv := by
    rw [Matrix.submatrix_mulVec_equiv,hv,Function.comp_id]
  change C*ᵥv=_
  rw [← hLift]
  rw [jointTrimmedConstraintMatrix_permute S hS l r]
  funext i
  simp [Matrix.mulVec,dotProduct,constraintPivotMatrix,Fintype.sum_sum_type,e]

set_option maxHeartbeats 1300000 in
theorem jointConstraintGraph_eq_of_zero (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) (v : JointSupportedEntry S → ℂ)
    (h : jointTrimmedConstraintMatrix S l r*ᵥv=0) :
    jointConstraintGraphMatrix S hS l r*ᵥ(v ∘ jointSplitIndexEquiv S hS ∘ Sum.inr)=v := by
  let e := jointSplitIndexEquiv S hS
  let P := jointTrimmedPivotMatrix S hS l r
  let Q := jointTrimmedFreeMatrix S hS l r
  let p := v ∘ e ∘ Sum.inl
  let f := v ∘ e ∘ Sum.inr
  let C := jointConstraintGraphCoefficients S hS l r
  have hu : IsUnit P.det := by
    rw [det_jointTrimmedPivotMatrix S hS l r hl hr]
    exact LinearEquiv.isUnit_det' (jointPathPivotAction l r hl hr)
  have hL := (jointTrimmedConstraintMatrix_mulVec_split S hS l r v).symm.trans h
  change P*ᵥp+Q*ᵥf=0 at hL
  have he : p=-(C*ᵥf) := by
    have ht := congrArg (fun v ↦ P⁻¹*ᵥv) hL
    rw [Matrix.mulVec_add,Matrix.mulVec_zero,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec] at ht
    exact eq_neg_of_add_eq_zero_left ht
  apply Function.LeftInverse.injective (f := fun (v : JointSupportedEntry S → ℂ) ↦ v ∘ e)
    (g := fun p ↦ p ∘ e.symm) (by intro v; funext j; simp)
  funext i
  change (jointConstraintGraphMatrix S hS l r*ᵥf) (e i)=v (e i)
  have hGraph : jointConstraintGraphMatrix S hS l r*ᵥf=
      (constraintKernelGraph C*ᵥf) ∘ e.symm := rfl
  rw [hGraph,Function.comp_apply,Equiv.symm_apply_apply]
  rcases i with i | q
  · change (constraintKernelGraph C*ᵥf) (.inl i)=p i
    rw [he,← Matrix.neg_mulVec]
    rfl
  · change (((1:Matrix (JointOffPivotEntry S) (JointOffPivotEntry S) ℂ)*ᵥf) q)=f q
    exact congrFun (Matrix.one_mulVec f) q

theorem jointTrimmedConstraintMatrix_mul_jointConstraintGraph (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) :
    jointTrimmedConstraintMatrix S l r*jointConstraintGraphMatrix S hS l r=0 := by
  let e := jointSplitIndexEquiv S hS
  let C := jointTrimmedConstraintMatrix S l r
  let P := jointTrimmedPivotMatrix S hS l r
  let Q := jointTrimmedFreeMatrix S hS l r
  let F := jointConstraintGraphCoefficients S hS l r
  have hu : IsUnit P.det := by
    rw [det_jointTrimmedPivotMatrix S hS l r hl hr]
    exact LinearEquiv.isUnit_det' (jointPathPivotAction l r hl hr)
  have hQ : Q=P*F := by
    change _=P*(P⁻¹*Q)
    rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.one_mul]
  let b := constraintKernelGraph F
  have h : C*(b.submatrix e.symm id)=C.submatrix id e*b := by
    ext i j
    simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq]
    rw [← e.sum_comp (fun p ↦ C i p*b (e.symm p) j)]
    simp
  change C*(b.submatrix e.symm id)=0
  rw [h,show C.submatrix id e=constraintPivotMatrix P Q from jointTrimmedConstraintMatrix_permute S hS l r,
    hQ,constraintKernelGraph_mul_eq_zero]

theorem jointConstraintGraph_range (S : Fin (n+1) → Fin (n+1) → Prop)
    [DecidableRel S] (hS : ∀ i j, JointScalarPivot i j → S i j) (l r : Fin (n+1) → ℂ)
    (hl : ∀ i,l i≠0) (hr : ∀ i,r i≠0) (v : JointSupportedEntry S → ℂ) :
    (∃ f, jointConstraintGraphMatrix S hS l r*ᵥf=v) ↔
      jointMatrixOfEntries S v*ᵥr=0 ∧ l ᵥ* jointMatrixOfEntries S v=0 := by
  have h (w : JointSupportedEntry S → ℂ) :
      jointTrimmedConstraintMatrix S l r*ᵥw=0 ↔
        jointMatrixOfEntries S w*ᵥr=0 ∧ l ᵥ* jointMatrixOfEntries S w=0 := by
    rw [← (jointPivotVectorEquiv n).injective.eq_iff, map_zero, jointTrimmedConstraintMatrix_mulVec]
    exact jointPathReducedAction_zero_iff l r (hr _) _
  rw [← h]
  constructor
  · rintro ⟨f,rfl⟩
    rw [Matrix.mulVec_mulVec,jointTrimmedConstraintMatrix_mul_jointConstraintGraph S hS l r hl hr,Matrix.zero_mulVec]
  · intro hz
    exact ⟨_, jointConstraintGraph_eq_of_zero S hS l r hl hr v hz⟩

end NHBandPoisson
