module

public import PeriodicBands.KernelSchurFactorization

/-! # Absolute determinant equals retained volume times kernel determinant

A row permutation identifies the stacked rectangular rows with the actual
square matrix. Schur complements of its row Gram give the identity without
choosing a full unitary completion.
-/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]

def rectangularVolume (A : Matrix ι ν ℂ) : ℝ := Real.sqrt (A * A.conjTranspose).det.re

theorem stacked_row_gram_determinant_row_equiv (M : Matrix ν ν ℂ) (A : Matrix ι ν ℂ) (B : Matrix κ ν ℂ)
    (e : (ι ⊕ κ) ≃ ν) (hRows : Matrix.fromRows A B = M.submatrix e id) :
    Matrix.det (Matrix.fromRows A B * (Matrix.fromRows A B).conjTranspose) = Matrix.det (M * M.conjTranspose) := by
  have hGram : Matrix.fromRows A B * (Matrix.fromRows A B).conjTranspose =
      (M * M.conjTranspose).submatrix e e := by
    rw [hRows]
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  rw [hGram, Matrix.det_submatrix_equiv_self]

theorem determinant_norm_kernel_factorization (M : Matrix ν ν ℂ) (A : Matrix ι ν ℂ) (B : Matrix κ ν ℂ)
    (e : (ι ⊕ κ) ≃ ν) (hRows : Matrix.fromRows A B = M.submatrix e id)
    (hGram : (A * A.conjTranspose).PosDef) (Q : Matrix ν κ ℂ)
    (hProjection : Q * Q.conjTranspose = 1 - A.conjTranspose * (A * A.conjTranspose)⁻¹ * A) :
    ‖M.det‖ = rectangularVolume A * ‖(B * Q).det‖ := by
  have hDet := (stacked_row_gram_determinant_row_equiv M A B e hRows).symm.trans
    (stacked_row_gram_kernel_factorization A B hGram Q hProjection)
  have hPositive := RCLike.pos_iff.mp hGram.det_pos
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at hPositive
  have hReal := congrArg Complex.re hDet
  simp only [square_gram_determinant_real, Complex.mul_re, hPositive.2, zero_mul, sub_zero] at hReal
  change ‖M.det‖ = Real.sqrt (A * A.conjTranspose).det.re * ‖(B * Q).det‖
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hPositive.1.le]
  exact hReal

end PeriodicBands
