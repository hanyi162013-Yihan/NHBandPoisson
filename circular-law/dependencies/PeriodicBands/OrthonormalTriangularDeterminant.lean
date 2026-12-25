module

public import PeriodicBands.AcceptedRowDeterminant

/-! # Exact determinant norm in a full orthonormal triangular row certificate -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem orthonormal_triangular_row_determinant_norm {w : ℕ}
    (u rows : Fin w → EuclideanSpace ℂ (Fin w)) (hu : Orthonormal ℂ u)
    (hTri : ∀ i j, i < j → ⟪u j, rows i⟫ = 0) :
    ‖Matrix.det (fun i j => (rows i) j)‖ = ∏ i, ‖⟪u i, rows i⟫‖ := by
  let A : Matrix (Fin w) (Fin w) ℂ := fun i j => (rows i) j
  let P := orthonormalCoordinateMatrix u
  let T := P * A.transpose
  have hT (i j : Fin w) : T i j = ⟪u i, rows j⟫ := by
    dsimp only [T, P, A, orthonormalCoordinateMatrix, Matrix.mul_apply, Matrix.transpose_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm]
  have hUpper : T.IsUpperTriangular := by
    intro i j hij
    rw [hT]
    exact hTri j i hij
  have hNorm : ‖T.det‖ = ‖A.det‖ := by
    rw [Matrix.det_mul, norm_mul, orthonormalCoordinateMatrix_det_norm u hu,
      one_mul, Matrix.det_transpose]
  change ‖A.det‖ = _
  rw [← hNorm, Matrix.det_of_isUpperTriangular hUpper, norm_prod]
  exact Finset.prod_congr rfl (fun i _ => congrArg norm (hT i i))

end PeriodicBands
