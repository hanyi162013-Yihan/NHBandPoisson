module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Basic

/-! The order (w_0,y_0,w_1,y_1,ldots,w_n) of the phase coordinates. -/

@[expose] public section

namespace NHBandPoisson

variable {n : ℕ}

def pathPhaseVertexIndex (j : Fin (n+1)) : Fin (2*n+1) :=
  ⟨2*j.val,by have := j.isLt; omega⟩

def pathPhaseEdgeIndex (e : Fin n) : Fin (2*n+1) :=
  ⟨2*e.val+1,by have := e.isLt; omega⟩

theorem pathPhaseIndex_bijective (n : ℕ) :
    Function.Bijective (Sum.elim (pathPhaseVertexIndex (n := n)) pathPhaseEdgeIndex) := by
  constructor
  · intro i j h
    have h' := congrArg Fin.val h
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg Sum.inl (Fin.ext (by dsimp [pathPhaseVertexIndex] at h'; omega))
    · exfalso
      dsimp [pathPhaseVertexIndex,pathPhaseEdgeIndex] at h'
      omega
    · exfalso
      dsimp [pathPhaseVertexIndex,pathPhaseEdgeIndex] at h'
      omega
    · exact congrArg Sum.inr (Fin.ext (by dsimp [pathPhaseEdgeIndex] at h'; omega))
  · intro k
    by_cases h : k.val%2=0
    · refine ⟨.inl ⟨k.val/2,by have := k.isLt; omega⟩,Fin.ext ?_⟩
      dsimp [pathPhaseVertexIndex]
      omega
    · refine ⟨.inr ⟨k.val/2,by have := k.isLt; omega⟩,Fin.ext ?_⟩
      dsimp [pathPhaseEdgeIndex]
      omega

noncomputable def pathPhaseIndexEquiv (n : ℕ) : (Fin (n+1) ⊕ Fin n) ≃ Fin (2*n+1) :=
  Equiv.ofBijective _ (pathPhaseIndex_bijective n)

@[simp] theorem pathPhaseIndexEquiv_vertex (j : Fin (n+1)) :
    pathPhaseIndexEquiv n (.inl j)=pathPhaseVertexIndex j := rfl

@[simp] theorem pathPhaseIndexEquiv_edge (e : Fin n) :
    pathPhaseIndexEquiv n (.inr e)=pathPhaseEdgeIndex e := rfl

@[simp] theorem pathPhaseIndexEquiv_symm_vertex (j : Fin (n+1)) :
    (pathPhaseIndexEquiv n).symm (pathPhaseVertexIndex j)=.inl j :=
  (pathPhaseIndexEquiv n).symm_apply_apply (.inl j)

@[simp] theorem pathPhaseIndexEquiv_symm_edge (e : Fin n) :
    (pathPhaseIndexEquiv n).symm (pathPhaseEdgeIndex e)=.inr e :=
  (pathPhaseIndexEquiv n).symm_apply_apply (.inr e)

theorem sum_pathPhaseCoordinates {M : Type*} [AddCommMonoid M] (f : Fin (2*n+1) → M) :
    (∑ i, f i)=(∑ j, f (pathPhaseVertexIndex j))+(∑ e, f (pathPhaseEdgeIndex e)) := by
  rw [← (pathPhaseIndexEquiv n).sum_comp f,Fintype.sum_sum_type]
  rfl

end NHBandPoisson
