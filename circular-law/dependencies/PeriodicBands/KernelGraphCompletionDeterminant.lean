module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Complex.Basic

/-! # A kernel graph evaluates a boundary-completed determinant by a determinant-one shear -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

theorem kernel_graph_completion_determinant {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix κ ι ℂ) (B : Matrix κ κ ℂ) (D : Matrix ι ι ℂ) (E : Matrix ι κ ℂ)
    (Y : Matrix κ ι ℂ) (hKernel : A + B * Y = 0) :
    (Matrix.fromBlocks D E A B).det = B.det * (D + E * Y).det := by
  let S : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := Matrix.fromBlocks 1 0 Y 1
  have hS : S.det = 1 := by
    simp only [S, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
  have hProduct : Matrix.fromBlocks D E A B * S = Matrix.fromBlocks (D + E * Y) E 0 B := by
    simp only [S, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, hKernel]
  have h := congrArg Matrix.det hProduct
  rw [Matrix.det_mul, hS, mul_one, Matrix.det_fromBlocks_zero₂₁] at h
  simpa only [mul_comm] using h

end PeriodicBands
