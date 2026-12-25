module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Analysis.Complex.Exponential

/-! The causal finite-rank Schur elimination in Section 15.2 with
the exact trace correction. The border itself can be singular. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

def crossoverFiniteDet₂ {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) : ℂ :=
  (1+A).det*Complex.exp (-A.trace)

theorem crossoverCausalBorder_det {I J : Type*} [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J]
    (K : Matrix I I ℂ) (D : Matrix I J ℂ) (E : Matrix J I ℂ)
    (hK : ∀ i j, i≤j → K i j=0) :
    (Matrix.fromBlocks (1+K) D E 0).det=(-E*(1+K)⁻¹*D).det := by
  have hTri : (1+K).IsLowerTriangular := by
    intro i j hij
    change i<j at hij
    rw [Matrix.add_apply,Matrix.one_apply_ne hij.ne,hK i j hij.le,add_zero]
  have hOne : (1+K).det=1 := by
    rw [Matrix.det_of_isLowerTriangular _ hTri]
    simp only [Matrix.add_apply,Matrix.one_apply_eq,hK _ _ le_rfl,add_zero,Finset.prod_const_one]
  let _ : Invertible (1+K) := Matrix.invertibleOfIsUnitDet _ (hOne ▸ isUnit_one)
  rw [Matrix.det_fromBlocks₁₁, hOne,one_mul,Matrix.invOf_eq_nonsing_inv,zero_sub,Matrix.neg_mul,Matrix.neg_mul]

theorem crossoverCausalBorder_regularized_det {I J : Type*}
    [Fintype I] [LinearOrder I] [Fintype J] [DecidableEq J]
    (K : Matrix I I ℂ) (D : Matrix I J ℂ) (E : Matrix J I ℂ)
    (hK : ∀ i j, i≤j → K i j=0) :
    let B := Matrix.fromBlocks (1+K) D E 0
    Complex.exp (-(Fintype.card J:ℂ))*crossoverFiniteDet₂ (B-1)=(-E*(1+K)⁻¹*D).det := by
  intro B
  have hTrace : (B-1).trace=-(Fintype.card J:ℂ) := by
    unfold B
    rw [Matrix.trace_sub,Matrix.trace_one,Fintype.card_sum,Nat.cast_add]
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,Finset.sum_const_zero,add_zero,
      Matrix.add_apply,Matrix.one_apply_eq,hK _ _ le_rfl,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    ring
  unfold crossoverFiniteDet₂
  rw [add_sub_cancel, hTrace,neg_neg]
  change Complex.exp (-(Fintype.card J:ℂ))*
      ((Matrix.fromBlocks (1+K) D E 0).det*Complex.exp (Fintype.card J:ℂ))=_
  rw [mul_left_comm,← Complex.exp_add,neg_add_cancel,Complex.exp_zero,mul_one,
    crossoverCausalBorder_det K D E hK]

end NHBandPoisson
