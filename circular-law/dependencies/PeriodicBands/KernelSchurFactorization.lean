module

public import PeriodicBands.RowKernelFrame
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # The exact retained-row determinant factorization through its kernel -/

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

theorem stacked_row_gram_kernel_factorization (A : Matrix ι ν ℂ) (B : Matrix κ ν ℂ)
    (hGram : (A * A.conjTranspose).PosDef) (Q : Matrix ν κ ℂ)
    (hProjection : Q * Q.conjTranspose = 1 - A.conjTranspose * (A * A.conjTranspose)⁻¹ * A) :
    Matrix.det (Matrix.fromRows A B * (Matrix.fromRows A B).conjTranspose) =
      Matrix.det (A * A.conjTranspose) * Matrix.det ((B * Q) * (B * Q).conjTranspose) := by
  let H := A * A.conjTranspose
  letI : Invertible H := hGram.isUnit.invertible
  have hSchur : B * B.conjTranspose - (B * A.conjTranspose) * H⁻¹ * (A * B.conjTranspose) =
      (B * Q) * (B * Q).conjTranspose := by
    calc
      _ = B * (1 - A.conjTranspose * H⁻¹ * A) * B.conjTranspose := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
        congr 1
        simp only [Matrix.mul_assoc]
      _ = B * (Q * Q.conjTranspose) * B.conjTranspose := by rw [hProjection]
      _ = _ := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromRows_mul_fromCols]
  have hDet := Matrix.det_fromBlocks₁₁ H (A * B.conjTranspose) (B * A.conjTranspose) (B * B.conjTranspose)
  rw [Matrix.invOf_eq_nonsing_inv, hSchur] at hDet
  exact hDet

theorem square_gram_determinant_real {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    (Matrix.det (M * M.conjTranspose)).re = ‖M.det‖ ^ 2 := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose]
  simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end PeriodicBands
