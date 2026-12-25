module

public import PeriodicBands.ScalarWordMinorPolynomial
public import BernoulliLinearAlgebra.ThreeBlockMaskComparison

/-! # Coordinate boundary rows delete their selected columns, leaving exactly the complementary recurrence minor in determinant norm -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem coordinate_completion_selected_minor_norm {γ κ ι : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (eRow : γ ≃ (κ ⊕ ι)) (eCol : (κ ⊕ ι) ≃ γ) (N : Matrix ι γ ℂ) :
    ‖((Matrix.fromRows ((1 : Matrix γ γ ℂ).submatrix (fun i => eCol (Sum.inl i)) id) N).submatrix eRow id).det‖ =
      ‖(N.submatrix id (fun j => eCol (Sum.inr j))).det‖ := by
  let A := Matrix.fromRows ((1 : Matrix γ γ ℂ).submatrix (fun i => eCol (Sum.inl i)) id) N
  have hBlocks : (A.submatrix eRow id).submatrix eRow.symm eCol =
      Matrix.fromBlocks (1 : Matrix κ κ ℂ) 0
        (N.submatrix id (fun j => eCol (Sum.inl j))) (N.submatrix id (fun j => eCol (Sum.inr j))) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [A, Matrix.one_apply, eCol.injective.eq_iff]
      | inr j => simp [A, Matrix.one_apply, eCol.injective.eq_iff]
    | inr i => cases j <;> simp [A]
  have hNorm := norm_det_submatrix_equiv_equiv_complex eRow.symm eCol (A.submatrix eRow id)
  rw [hBlocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hNorm
  exact hNorm.symm

theorem coordinate_completion_column_minor_norm {γ κ ι : Type*}
    [Fintype γ] [DecidableEq γ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (q eCol : (κ ⊕ ι) ≃ γ) (N : Matrix ι γ ℂ) :
    ‖((Matrix.fromRows ((1 : Matrix γ γ ℂ).submatrix (fun i => eCol (Sum.inl i)) id) N).submatrix id q).det‖ =
      ‖(N.submatrix id (fun j => eCol (Sum.inr j))).det‖ := by
  let A := Matrix.fromRows ((1 : Matrix γ γ ℂ).submatrix (fun i => eCol (Sum.inl i)) id) N
  have hReindex := norm_det_submatrix_equiv_equiv_complex q q (A.submatrix q.symm id)
  have hMatrix : (A.submatrix q.symm id).submatrix q q = A.submatrix id q := by
    ext i j
    simp [A]
  rw [hMatrix] at hReindex
  exact hReindex.trans (coordinate_completion_selected_minor_norm q.symm eCol N)

end PeriodicBands
