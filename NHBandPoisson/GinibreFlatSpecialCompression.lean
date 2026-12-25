module

public import NHBandPoisson.GinibreCycleFourierUnitary
public import NHBandPoisson.GinibreFlatSpecialMode
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The compressed flat scalar special determinant is the product of its nonconstant mode determinants. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Kronecker

namespace NHBandPoisson

def ginibreCycleNonconstantCompression (l : ℕ) (A : Matrix (Fin (l+1)) (Fin (l+1)) ℂ) :
    Matrix (Fin l) (Fin l) ℂ :=
  ((ginibreUnitaryCycleFourier l).valᴴ*A*(ginibreUnitaryCycleFourier l).val).submatrix Fin.succ Fin.succ

@[simp] theorem ginibreCycleNonconstantCompression_one (l : ℕ) :
    ginibreCycleNonconstantCompression l 1=1 := by
  let U := ginibreUnitaryCycleFourier l
  have h : U.valᴴ*U.val=1 := Unitary.star_mul_self_of_mem U.property
  unfold ginibreCycleNonconstantCompression
  rw [Matrix.mul_one,h]
  ext i j
  simp only [Matrix.submatrix_apply,Matrix.one_apply,Fin.succ_inj]

theorem ginibreCycleNonconstantCompression_one_sub_average (l : ℕ) :
    ginibreCycleNonconstantCompression l (1-ginibreCycleAveragingComplex (l+1)) =
      Matrix.diagonal (fun j : Fin l ↦ ((1-cycleAveragingFourierValue (l+1) j.succ:ℝ):ℂ)) := by
  let U := ginibreUnitaryCycleFourier l
  let P := ginibreCycleAveragingComplex (l+1)
  have h : U.valᴴ*U.val=1 := Unitary.star_mul_self_of_mem U.property
  have hP := ginibreUnitaryCycleFourier_diagonalizes_average l
  change (U.valᴴ*(1-P)*U.val).submatrix Fin.succ Fin.succ=_
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,h,hP]
  ext i j
  by_cases hij : i=j <;> simp [Matrix.submatrix_apply,Matrix.one_apply,Matrix.diagonal_apply,hij]

theorem ginibreCycleNonconstantCompression_one_sub_average_sq (l : ℕ) :
    ginibreCycleNonconstantCompression l (1-(ginibreCycleAveragingComplex (l+1))^2) =
      Matrix.diagonal (fun j : Fin l ↦ ((1-(cycleAveragingFourierValue (l+1) j.succ)^2:ℝ):ℂ)) := by
  let U := ginibreUnitaryCycleFourier l
  let P := ginibreCycleAveragingComplex (l+1)
  have h : U.valᴴ*U.val=1 := Unitary.star_mul_self_of_mem U.property
  have h' : U.val*U.valᴴ=1 := Unitary.mul_star_self_of_mem U.property
  have hP : U.valᴴ*P*U.val=
      Matrix.diagonal (fun j : Fin (l+1) ↦ (cycleAveragingFourierValue (l+1) j:ℂ)) :=
    ginibreUnitaryCycleFourier_diagonalizes_average l
  have hS : U.valᴴ*P^2*U.val=(U.valᴴ*P*U.val)*(U.valᴴ*P*U.val) := by
    calc
      _ = U.valᴴ*P*1*P*U.val := by rw [Matrix.mul_one,pow_two,Matrix.mul_assoc U.valᴴ P P]
      _ = _ := by rw [← h']; noncomm_ring
  change (U.valᴴ*(1-P^2)*U.val).submatrix Fin.succ Fin.succ=_
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,h,hS,hP,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i=j <;> simp [Matrix.submatrix_apply,Matrix.one_apply,Matrix.diagonal_apply,hij,pow_two]

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ

def ginibreFlatCycleSpecial (l : ℕ) (a : ℂ) (u : ComplexUnitary I) :
    Matrix ((Fin l × I) ⊕ (Fin l × I)) ((Fin l × I) ⊕ (Fin l × I)) ℂ :=
  let P := ginibreCycleAveragingComplex (l+1)
  let Q := ginibreCycleNonconstantCompression l
  Matrix.fromBlocks
    ((Q 1) ⊗ₖ (((1-‖a‖^2:ℝ):ℂ) • u.val))
    ((Q (1-P)) ⊗ₖ (a • (1:M)))
    ((Q (1-P)) ⊗ₖ ((-star a) • (1:M)))
    ((Q (1-P^2)) ⊗ₖ u.valᴴ)

theorem det_ginibreFlatCycleSpecial (l : ℕ) (a : ℂ) (u : ComplexUnitary I) (ha : ‖a‖^2<1) :
    (ginibreFlatCycleSpecial l a u).det =
      (ginibreAngularHessianNonconstant l (‖a‖^2)).det^(Fintype.card I) := by
  let e : (I ⊕ I) × Fin l ≃ (Fin l × I) ⊕ (Fin l × I) :=
    (Equiv.prodComm _ _).trans (Equiv.prodSumDistrib _ _ _)
  let d (j : Fin l) := ginibreFlatSpecialMode a (cycleAveragingFourierValue (l+1) j.succ) u
  have h : (ginibreFlatCycleSpecial l a u).submatrix e e=Matrix.blockDiagonal d := by
    unfold ginibreFlatCycleSpecial
    dsimp only
    rw [ginibreCycleNonconstantCompression_one,ginibreCycleNonconstantCompression_one_sub_average,
      ginibreCycleNonconstantCompression_one_sub_average_sq]
    ext ⟨i|i,r⟩ ⟨j|j,s⟩
    all_goals
      by_cases h : r=s
      · subst s
        simp [e,d,Matrix.submatrix_apply,Matrix.blockDiagonal_apply',ginibreFlatSpecialMode,
          Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,mul_comm] <;> ring
      · simp [e,d,Matrix.submatrix_apply,Matrix.blockDiagonal_apply',Matrix.kronecker_apply,
          Matrix.one_apply,Matrix.diagonal_apply,h]
  calc
    _ = ((ginibreFlatCycleSpecial l a u).submatrix e e).det :=
      (Matrix.det_submatrix_equiv_self e _).symm
    _ = ∏ j : Fin l, (d j).det := by rw [h,Matrix.det_blockDiagonal]
    _ = _ := by
      rw [det_ginibreAngularHessianNonconstant]
      have hProd := Fin.prod_univ_eq_prod_range (fun j : ℕ ↦
        (ginibreFlatSpecialMode a (cycleAveragingFourierValue (l+1) (j+1)) u).det) l
      change (∏ j : Fin l,
        (ginibreFlatSpecialMode a (cycleAveragingFourierValue (l+1) ((j:ℕ)+1)) u).det)=_
      rw [hProd,prod_det_ginibreFlatSpecialNonconstantModes a u ha l]

end NHBandPoisson
