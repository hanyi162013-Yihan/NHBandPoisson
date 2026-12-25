module

public import NHBandPoisson.GaussianConstraintCovariance
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! Under a linear constraint with an invertible terminal block, the
Schur complement is the covariance in the free coordinates. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {F J : Type*} [Fintype F] [Fintype J] [DecidableEq F] [DecidableEq J]

def gaussianConstraintFreeReadout : Matrix F (F ⊕ J) ℂ := Matrix.fromCols 1 0

theorem det_gaussianConstraintFreeCovariance
    {S : Matrix (F ⊕ J) (F ⊕ J) ℂ} (A : Matrix J (F ⊕ J) ℂ)
    (hQ : (gaussianConstraintCovariance S A).PosDef) :
    let B := gaussianConstraintFreeReadout (F:=F) (J:=J)
    let P := gaussianConstraintResidual S A
    let Q := gaussianConstraintCovariance S A
    (B*(P*S*Pᴴ)*Bᴴ).det*Q.det = S.det*(A.toCols₂ᴴ*A.toCols₂).det := by
  intro B P Q
  let V := Matrix.fromRows B A
  let X := B*S*Bᴴ
  let Y := B*S*Aᴴ
  let Z := A*S*Bᴴ
  let _ : Invertible Q := hQ.isUnit.invertible
  have hB : V=Matrix.fromBlocks 1 0 A.toCols₁ A.toCols₂ := by
    ext (i|i) (j|j) <;> rfl
  have hV : V.det=A.toCols₂.det := by
    rw [hB,Matrix.det_fromBlocks_zero₁₂,Matrix.det_one,one_mul]
  have hBlock : V*S*Vᴴ=Matrix.fromBlocks X Y Z Q := by
    ext (i|i) (j|j) <;>
      simp [V,X,Y,Z,Q,gaussianConstraintCovariance,Matrix.mul_apply,Matrix.conjTranspose_apply]
  have hDet : (Matrix.fromBlocks X Y Z Q).det=Q.det*(X-Y*Q⁻¹*Z).det := by
    rw [Matrix.det_fromBlocks₂₂,Matrix.invOf_eq_nonsing_inv]
  have hCond : B*(P*S*Pᴴ)*Bᴴ=X-Y*Q⁻¹*Z := by
    rw [gaussianConstraintResidual_covariance_eq S A ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit),
      Matrix.mul_sub,Matrix.sub_mul]
    unfold X Y Z Q gaussianConstraintRegression
    simp only [Matrix.mul_assoc]
  rw [hCond,mul_comm,← hDet,← hBlock,Matrix.det_mul,Matrix.det_mul,hV,Matrix.det_conjTranspose,
    Matrix.det_mul,Matrix.det_conjTranspose,hV]
  ring

theorem posDef_gaussianConstraintFreeCovariance
    {S : Matrix (F ⊕ J) (F ⊕ J) ℂ} (hS : S.PosDef)
    (A : Matrix J (F ⊕ J) ℂ) (hA : IsUnit A.toCols₂.det)
    (hQ : (gaussianConstraintCovariance S A).PosDef) :
    let B := gaussianConstraintFreeReadout (F:=F) (J:=J)
    let P := gaussianConstraintResidual S A
    (B*(P*S*Pᴴ)*Bᴴ).PosDef := by
  intro B P
  apply (gaussianConstraintResidual_covariance_posSemidef hS.posSemidef A
    |>.mul_mul_conjTranspose_same B).posDef_iff_det_ne_zero.mpr
  intro h
  have hd := det_gaussianConstraintFreeCovariance A hQ
  change (B*(P*S*Pᴴ)*Bᴴ).det*_= _ at hd
  rw [h,zero_mul,Matrix.det_mul,Matrix.det_conjTranspose] at hd
  exact (mul_ne_zero hS.det_pos.ne' (mul_ne_zero (star_ne_zero.mpr hA.ne_zero) hA.ne_zero)) hd.symm

end NHBandPoisson
