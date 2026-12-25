module

public import NHBandPoisson.OneColumnCauchyBinet
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Maximal minors of an orthogonal projection and their application to
the fixed-parameter kernel Jacobian. -/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace NHBandPoisson

theorem unitary_adjugate_eq_det_smul_conjTranspose {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U * Uᴴ = 1) : U.adjugate = U.det • Uᴴ := by
  calc
    _ = U.adjugate * (U * Uᴴ) := by rw [hU, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]

theorem norm_det_eq_one_of_mul_conjTranspose {I : Type*} [Fintype I] [DecidableEq I]
    (U : Matrix I I ℂ) (hU : U * Uᴴ = 1) : ‖U.det‖ = 1 := by
  have h := congrArg (fun A : Matrix I I ℂ ↦ ‖A.det‖) hU
  change ‖(U * Uᴴ).det‖ = ‖(1 : Matrix I I ℂ).det‖ at h
  rw [Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star,
    Matrix.det_one, norm_one] at h
  nlinarith only [h,norm_nonneg U.det]

/-- Deleting the first row of a unitary gives a projection whose maximal
minors equal the conjugated coordinates of that row up to cofactor signs
and the common determinant of the unitary. -/
theorem det_delete_unitary_projection_column {n : ℕ}
    (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hU : U * Uᴴ = 1) (d : Fin (n+1)) :
    (U.submatrix Fin.succ d.succAbove).det =
      (-1 : ℂ) ^ d.val * U.det * conj (U 0 d) := by
  have h := congrArg (fun A : Matrix (Fin (n+1)) (Fin (n+1)) ℂ ↦ A d 0)
    (unitary_adjugate_eq_det_smul_conjTranspose U hU)
  change U.adjugate d 0 = U.det * conj (U 0 d) at h
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at h
  simp only [Fin.val_zero, zero_add, Fin.succAbove_zero] at h
  have hs : (-1 : ℂ)^d.val * (-1 : ℂ)^d.val = 1 := by rw [← mul_pow]; simp
  calc
    _ = ((-1 : ℂ)^d.val * (-1 : ℂ)^d.val) * (U.submatrix Fin.succ d.succAbove).det := by
      rw [hs, one_mul]
    _ = _ := by rw [mul_assoc, h, ← mul_assoc]

/-- The projected determinant is the contraction of the signed row
cofactors against the omitted output direction, in squared modulus. -/
theorem norm_det_projected_eq_signed_cofactors {n : ℕ}
    (U : Matrix (Fin (n+1)) (Fin (n+1)) ℂ) (hU : U * Uᴴ = 1)
    (C : Matrix (Fin (n+1)) (Fin n) ℂ) :
    ‖((U.submatrix Fin.succ id) * C).det‖^2 =
      ‖∑ d : Fin (n+1), conj (U 0 d) * ((-1 : ℂ)^d.val * (C.submatrix d.succAbove id).det)‖^2 := by
  have h (d : Fin (n+1)) :
      ((U.submatrix Fin.succ id).submatrix id d.succAbove).det *
          (C.submatrix d.succAbove id).det =
        U.det * (conj (U 0 d) * ((-1 : ℂ)^d.val * (C.submatrix d.succAbove id).det)) := by
    change (U.submatrix Fin.succ d.succAbove).det * _ = _
    rw [det_delete_unitary_projection_column U hU d]
    ring
  rw [det_mul_eq_sum_deleted_column]
  simp_rw [h]
  rw [← Finset.mul_sum, norm_mul, norm_det_eq_one_of_mul_conjTranspose U hU, one_mul]

end NHBandPoisson
