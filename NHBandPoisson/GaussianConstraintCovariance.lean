module

public import Mathlib.Analysis.Matrix.Order

/-! The residual of Gaussian linear regression has covariance equal to
the Schur complement of the constraint covariance. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def gaussianConstraintCovariance (S : Matrix I I ℂ) (A : Matrix J I ℂ) : Matrix J J ℂ :=
  A*S*Aᴴ

def gaussianConstraintRegression (S : Matrix I I ℂ) (A : Matrix J I ℂ) : Matrix I J ℂ :=
  S*Aᴴ*(gaussianConstraintCovariance S A)⁻¹

def gaussianConstraintResidual (S : Matrix I I ℂ) (A : Matrix J I ℂ) : Matrix I I ℂ :=
  1-gaussianConstraintRegression S A*A

omit [DecidableEq I] in
theorem mul_gaussianConstraintRegression (S : Matrix I I ℂ) (A : Matrix J I ℂ)
    (h : IsUnit (gaussianConstraintCovariance S A).det) :
    A*gaussianConstraintRegression S A=1 := by
  unfold gaussianConstraintRegression
  rw [← Matrix.mul_assoc A _ _,← Matrix.mul_assoc A S Aᴴ]
  exact Matrix.mul_nonsing_inv _ h

theorem mul_gaussianConstraintResidual (S : Matrix I I ℂ) (A : Matrix J I ℂ)
    (h : IsUnit (gaussianConstraintCovariance S A).det) : A*gaussianConstraintResidual S A=0 := by
  unfold gaussianConstraintResidual
  rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,
    mul_gaussianConstraintRegression S A h,Matrix.one_mul,sub_self]

theorem gaussianConstraintResidual_cross_eq_zero (S : Matrix I I ℂ) (A : Matrix J I ℂ)
    (h : IsUnit (gaussianConstraintCovariance S A).det) :
    gaussianConstraintResidual S A*S*Aᴴ=0 := by
  let C := gaussianConstraintCovariance S A
  let R := gaussianConstraintRegression S A
  have hR : R*C=S*Aᴴ := by
    unfold R gaussianConstraintRegression
    change (S*Aᴴ)*C⁻¹*C=_
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ h,Matrix.mul_one]
  change (1-R*A)*S*Aᴴ=_
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_assoc R A S,
    Matrix.mul_assoc R (A*S) Aᴴ]
  exact sub_eq_zero.mpr hR.symm

theorem gaussianConstraintResidual_covariance_eq (S : Matrix I I ℂ) (A : Matrix J I ℂ)
    (h : IsUnit (gaussianConstraintCovariance S A).det) :
    let P := gaussianConstraintResidual S A
    P*S*Pᴴ=S-gaussianConstraintRegression S A*A*S := by
  intro P
  let R := gaussianConstraintRegression S A
  have hP : Pᴴ=1-Aᴴ*Rᴴ := by
    change (1-R*A)ᴴ=_
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_mul]
  rw [hP,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc (P*S) Aᴴ Rᴴ]
  rw [show P*S*Aᴴ=0 from gaussianConstraintResidual_cross_eq_zero S A h,
    Matrix.zero_mul,sub_zero]
  change (1-R*A)*S=_
  rw [Matrix.sub_mul,Matrix.one_mul]

theorem gaussianConstraintResidual_covariance_le {S : Matrix I I ℂ} {A : Matrix J I ℂ}
    (hS : S.PosSemidef) (hC : (gaussianConstraintCovariance S A).PosDef) :
    let P := gaussianConstraintResidual S A
    (S-P*S*Pᴴ).PosSemidef := by
  intro P
  let C := gaussianConstraintCovariance S A
  let B := S*Aᴴ
  have hB : Bᴴ=A*S := by
    unfold B
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hS.isHermitian.eq]
  have hD : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  rw [gaussianConstraintResidual_covariance_eq S A hD,sub_sub_cancel]
  change (B*C⁻¹*A*S).PosSemidef
  rw [Matrix.mul_assoc (B*C⁻¹) A S,← hB]
  exact hC.inv.posSemidef.mul_mul_conjTranspose_same B

theorem gaussianConstraintResidual_covariance_posSemidef {S : Matrix I I ℂ} (hS : S.PosSemidef)
    (A : Matrix J I ℂ) :
    let P := gaussianConstraintResidual S A
    (P*S*Pᴴ).PosSemidef :=
  hS.mul_mul_conjTranspose_same _

end NHBandPoisson
