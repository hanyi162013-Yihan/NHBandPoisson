module

public import NHBandPoisson.JointPhaseSplitMatrix
public import NHBandPoisson.RankOneDetMultiAffine

/-! Factoring the vertex phase out of each edge row leaves one independent
relative phase in that row of the mixed amplitude block. -/

@[expose] public section

open scoped Matrix NNReal ComplexConjugate

namespace NHBandPoisson

variable {n : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

def pathPhaseEdgeDiagonal (y : Fin n → ℂ) (anchor : ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.diagonal (Fin.lastCases anchor y)

def pathPhaseEdgeRowFactor (ε : Fin (n+1) → ℂ) : Fin (n+1) ⊕ J → ℂ :=
  Sum.elim (Fin.lastCases 1 (fun e ↦ ε e.castSucc)) (fun _ ↦ 1)

def pathPhaseRelative (ε : Fin (n+1) → ℂ) (e : Fin n) : ℂ :=
  conj (ε e.castSucc)*ε e.succ

def pathPhaseEdgeMatrixRow (e : Fin n) : Fin (n+1) ⊕ J → ℂ :=
  Pi.single (.inl e.castSucc) 1

def pathPhaseEdgeMatrixRight (β : J → Fin (n+1)) (E : Matrix (Fin (n+1)) J ℂ) (e : Fin n) :
    Fin (n+1) ⊕ J → ℂ :=
  Sum.elim (fun _ ↦ 0) (fun j ↦ if β j=e.succ then E e.castSucc j else 0)

def pathPhaseLeftMixedBlock (β : J → Fin (n+1)) (E : Matrix (Fin (n+1)) J ℂ) :
    Matrix (Fin (n+1)) J ℂ :=
  Matrix.of fun i j ↦ if β j=i then E i j else 0

def pathPhaseFactoredBase (β : J → Fin (n+1)) (y : Fin n → ℂ) (anchor : ℂ)
    (E : Matrix (Fin (n+1)) J ℂ) (F : Matrix J (Fin (n+1)) ℂ) (Z : Matrix J J ℂ) :
    Matrix (Fin (n+1) ⊕ J) (Fin (n+1) ⊕ J) ℂ :=
  Matrix.fromBlocks (pathPhaseEdgeDiagonal y anchor) (pathPhaseLeftMixedBlock β E) F Z

def pathPhaseRotatedBlocks (β : J → Fin (n+1)) (y : Fin n → ℂ) (anchor : ℂ)
    (E : Matrix (Fin (n+1)) J ℂ) (F : Matrix J (Fin (n+1)) ℂ) (Z : Matrix J J ℂ)
    (ε : Fin (n+1) → ℂ) : Matrix (Fin (n+1) ⊕ J) (Fin (n+1) ⊕ J) ℂ :=
  Matrix.fromBlocks (pathPhaseEdgeDiagonal (fun e ↦ ε e.castSucc*y e) anchor)
    (E*Matrix.diagonal (ε ∘ β)) F Z

theorem pathPhaseRotatedBlocks_factor (β : J → Fin (n+1)) (y : Fin n → ℂ) (anchor : ℂ)
    (E : Matrix (Fin (n+1)) J ℂ) (F : Matrix J (Fin (n+1)) ℂ) (Z : Matrix J J ℂ)
    (hLast : ∀ j, E (Fin.last n) j=0)
    (hNear : ∀ (e : Fin n) j, E e.castSucc j≠0 → β j=e.castSucc ∨ β j=e.succ)
    (ε : Fin (n+1) → ℂ) (hε : ∀ j, ‖ε j‖₊=1) :
    pathPhaseRotatedBlocks β y anchor E F Z ε=
      Matrix.diagonal (pathPhaseEdgeRowFactor ε)*
        (pathPhaseFactoredBase β y anchor E F Z+
          ∑ e : Fin n, pathPhaseRelative ε e •
            Matrix.vecMulVec (pathPhaseEdgeMatrixRow e) (pathPhaseEdgeMatrixRight β E e)) := by
  have hN (i : Fin (n+1)) : ‖ε i‖=1 := congrArg NNReal.toReal (hε i)
  have hUnit (i : Fin (n+1)) : ε i*conj (ε i)=1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hN,one_pow,Complex.ofReal_one]
  ext p q
  rcases p with p | p <;> rcases q with q | q
  · simp only [pathPhaseRotatedBlocks,Matrix.fromBlocks_apply₁₁,Matrix.diagonal_mul,
      Matrix.add_apply,pathPhaseFactoredBase,Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
      pathPhaseEdgeMatrixRight,Sum.elim_inl,mul_zero,smul_zero,Finset.sum_const_zero,add_zero,pathPhaseEdgeDiagonal]
    by_cases hpq : p=q
    · subst q
      simp only [Matrix.diagonal_apply_eq,pathPhaseEdgeRowFactor,Sum.elim_inl]
      refine Fin.lastCases ?_ (fun e ↦ ?_) p <;> simp
    · simp [Matrix.diagonal_apply_ne _ hpq]
  · simp only [pathPhaseRotatedBlocks,Matrix.fromBlocks_apply₁₂,Matrix.mul_diagonal,Function.comp_apply,
      Matrix.diagonal_mul,Matrix.add_apply,pathPhaseFactoredBase,Matrix.sum_apply,Matrix.smul_apply,
      Matrix.vecMulVec_apply,pathPhaseEdgeMatrixRight,Sum.elim_inr,pathPhaseLeftMixedBlock,Matrix.of_apply,
      pathPhaseEdgeRowFactor,Sum.elim_inl]
    refine Fin.lastCases ?_ (fun e ↦ ?_) p
    · simp [hLast,pathPhaseEdgeMatrixRow,Pi.single_apply,Fin.castSucc_ne_last]
    · have hSum : (∑ f : Fin n,
          pathPhaseRelative ε f • (pathPhaseEdgeMatrixRow (J := J) f (.inl e.castSucc)*
            (if β q=f.succ then E f.castSucc q else 0)))=
          pathPhaseRelative ε e*(if β q=e.succ then E e.castSucc q else 0) := by
        rw [Finset.sum_eq_single e]
        · simp [pathPhaseEdgeMatrixRow,smul_eq_mul]
        · intro f _ hf
          have he : (Sum.inl e.castSucc : Fin (n+1) ⊕ J)≠.inl f.castSucc :=
            fun h ↦ hf (Fin.castSucc_injective _ (Sum.inl.inj h)).symm
          simp [pathPhaseEdgeMatrixRow,Pi.single_apply,he]
        · simp
      rw [hSum,Fin.lastCases_castSucc]
      by_cases hE : E e.castSucc q=0
      · simp [hE]
      · rcases hNear e q hE with h | h
        · have hne : e.castSucc≠e.succ := by
            intro h'
            have hv := congrArg Fin.val h'
            simp only [Fin.val_succ,Fin.val_castSucc] at hv
            omega
          simp [h,hne,mul_comm]
        · have hne : e.succ≠e.castSucc := by
            intro h'
            have hv := congrArg Fin.val h'
            simp only [Fin.val_succ,Fin.val_castSucc] at hv
            omega
          simp only [h,hne,ite_false,ite_true,zero_add,pathPhaseRelative]
          calc
            _ = (ε e.castSucc*conj (ε e.castSucc))*(ε e.succ*E e.castSucc q) := by
              rw [hUnit,one_mul]
              ring
            _ = _ := by ring
  · simp [pathPhaseRotatedBlocks,pathPhaseFactoredBase,pathPhaseEdgeRowFactor,pathPhaseEdgeMatrixRow,
      Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.single_apply]
  · simp [pathPhaseRotatedBlocks,pathPhaseFactoredBase,pathPhaseEdgeRowFactor,pathPhaseEdgeMatrixRow,
      Matrix.sum_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,Pi.single_apply]

end NHBandPoisson
