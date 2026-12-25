module

public import PeriodicBands.GraphVolumeInverseBound
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # Every actual Schur-complement entry is a bordered determinant ratio -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def borderedBlockEntry {r s : ℕ} (K : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin s) ℂ) (C : Matrix (Fin s) (Fin r) ℂ)
    (D : Matrix (Fin s) (Fin s) ℂ) (i j : Fin s) :
    Matrix (Fin r ⊕ Fin 1) (Fin r ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks K (B.submatrix id (fun _ : Fin 1 => j))
    (C.submatrix (fun _ : Fin 1 => i) id)
    (D.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j))

theorem bordered_block_entry_det {r s : ℕ} (K : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin s) ℂ) (C : Matrix (Fin s) (Fin r) ℂ)
    (D : Matrix (Fin s) (Fin s) ℂ) (hK : K.det ≠ 0) (i j : Fin s) :
    (borderedBlockEntry K B C D i j).det = K.det * (D - C * K⁻¹ * B) i j := by
  letI : Invertible K := ((Matrix.isUnit_iff_isUnit_det K).mpr (isUnit_iff_ne_zero.mpr hK)).invertible
  have h := Matrix.det_fromBlocks₁₁ K (B.submatrix id (fun _ : Fin 1 => j))
    (C.submatrix (fun _ : Fin 1 => i) id)
    (D.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j))
  have hSchur : D.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) -
      C.submatrix (fun _ : Fin 1 => i) id * K⁻¹ * B.submatrix id (fun _ : Fin 1 => j) =
      (D - C * K⁻¹ * B).submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j) := by
    ext u v
    rfl
  rw [Matrix.invOf_eq_nonsing_inv, hSchur, Matrix.det_fin_one] at h
  exact h

theorem schur_entry_eq_bordered_ratio {r s : ℕ} (K : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin s) ℂ) (C : Matrix (Fin s) (Fin r) ℂ)
    (D : Matrix (Fin s) (Fin s) ℂ) (hK : K.det ≠ 0) (i j : Fin s) :
    (D - C * K⁻¹ * B) i j = (borderedBlockEntry K B C D i j).det / K.det := by
  rw [bordered_block_entry_det K B C D hK]
  field_simp

theorem schur_operator_bound_from_bordered_ratios {r s : ℕ} (K : Matrix (Fin r) (Fin r) ℂ)
    (B : Matrix (Fin r) (Fin s) ℂ) (C : Matrix (Fin s) (Fin r) ℂ)
    (D : Matrix (Fin s) (Fin s) ℂ) (hK : K.det ≠ 0) {bound : ℝ} (hBound : 0 ≤ bound)
    (hBorder : ∀ i j, ‖(borderedBlockEntry K B C D i j).det‖ / ‖K.det‖ ≤ bound) :
    ‖D - C * K⁻¹ * B‖ ≤ s * bound := by
  apply square_operator_le_dimension_mul_entry_bound _ hBound
  intro i j
  rw [schur_entry_eq_bordered_ratio K B C D hK, norm_div]
  exact hBorder i j

end PeriodicBands
