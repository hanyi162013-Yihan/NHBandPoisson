module

public import NHBandPoisson.JointConstraintWeightedPivots
public import Mathlib.Algebra.BigOperators.Fin

/-! Solve the path-supported simultaneous eigenline equations with
the off-pivot entries fixed. -/

@[expose] public section

open scoped Matrix

namespace NHBandPoisson

variable {K : Type*} [Field K] {n : ℕ}

def jointPathFreeMatrix (H : Matrix (Fin (n+1)) (Fin (n+1)) K) : Matrix (Fin (n+1)) (Fin (n+1)) K :=
  Matrix.of fun i j ↦ if i=j ∨ i.val+1=j.val then 0 else H i j

noncomputable def jointPathConstraintChart (l r : Fin (n+1) → K)
    (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0) (H : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    Matrix (Fin (n+1)) (Fin (n+1)) K :=
  H+jointPathPivotMatrix ((jointPathPivotAction l r hl hr).symm (-(jointPathReducedAction l r H)))

theorem jointPathReducedAction_add (l r : Fin (n+1) → K) (H J : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    jointPathReducedAction l r (H+J)=jointPathReducedAction l r H+jointPathReducedAction l r J := by
  apply Prod.ext
  · simp [jointPathReducedAction,Matrix.add_mulVec]
  · funext i
    simp [jointPathReducedAction,Matrix.vecMul_add]

theorem jointPathConstraintChart_reducedAction (l r : Fin (n+1) → K)
    (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0) (H : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    jointPathReducedAction l r (jointPathConstraintChart l r hl hr H)=0 := by
  unfold jointPathConstraintChart
  rw [jointPathReducedAction_add,jointPathReducedAction_pivotMatrix l r hl hr,LinearEquiv.apply_symm_apply,
    add_neg_cancel]

theorem jointPathReducedAction_zero_iff (l r : Fin (n+1) → K) (hr : r (Fin.last n)≠0)
    (H : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    jointPathReducedAction l r H=0 ↔ H*ᵥ r=0 ∧ l ᵥ* H=0 := by
  constructor
  · intro h
    have hR : H*ᵥr=0 := congrArg Prod.fst h
    have hL (i : Fin n) : (l ᵥ*H) i.castSucc=0 := congrFun (congrArg Prod.snd h) i
    refine ⟨hR,?_⟩
    have hDot := Matrix.dotProduct_mulVec l H r
    rw [hR,dotProduct_zero] at hDot
    unfold dotProduct at hDot
    rw [Fin.sum_univ_castSucc] at hDot
    simp only [hL,zero_mul,Finset.sum_const_zero,zero_add] at hDot
    have hLast : (l ᵥ*H) (Fin.last n)=0 := (mul_eq_zero.mp hDot.symm).resolve_right hr
    funext i
    refine Fin.lastCases ?_ (fun e ↦ ?_) i
    · exact hLast
    · exact hL e
  · rintro ⟨hR,hL⟩
    apply Prod.ext
    · exact hR
    · simp [jointPathReducedAction,hL,Function.comp_def,Pi.zero_def]

theorem jointPathConstraintChart_eigenlines (l r : Fin (n+1) → K)
    (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0) (H : Matrix (Fin (n+1)) (Fin (n+1)) K) :
    jointPathConstraintChart l r hl hr H*ᵥ r=0 ∧ l ᵥ* jointPathConstraintChart l r hl hr H=0 :=
  (jointPathReducedAction_zero_iff l r (hr _) _).mp (jointPathConstraintChart_reducedAction l r hl hr H)

theorem jointPathConstraintChart_recovers (l r : Fin (n+1) → K)
    (hl : ∀ i, l i≠0) (hr : ∀ i, r i≠0) (H : Matrix (Fin (n+1)) (Fin (n+1)) K)
    (p : JointPathPivotCoordinates K n)
    (h : jointPathReducedAction l r (H+jointPathPivotMatrix p)=0) :
    jointPathConstraintChart l r hl hr H=H+jointPathPivotMatrix p := by
  rw [jointPathReducedAction_add,jointPathReducedAction_pivotMatrix l r hl hr] at h
  have he : jointPathPivotAction l r hl hr p=-(jointPathReducedAction l r H) :=
    eq_neg_of_add_eq_zero_right h
  unfold jointPathConstraintChart
  rw [← he,LinearEquiv.symm_apply_apply]

end NHBandPoisson
