module

public import PeriodicBands.RowRestrictionOperatorNorm
public import PeriodicBands.SingularValueCompositionBounds

/-! # Euclidean singular values and norms are invariant under row/column reindexing -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem to_euclidean_lin_column_restriction {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] (c : ν ↪ κ) (A : Matrix ι κ ℂ) :
    (A.submatrix id c).toEuclideanLin = A.toEuclideanLin ∘ₗ (euclideanCoordinateEmbedding c).toLinearMap := by
  apply (EuclideanSpace.basisFun ν ℂ).toBasis.ext
  intro j
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, LinearMap.comp_apply,
    LinearIsometry.coe_toLinearMap]
  rw [show euclideanCoordinateEmbedding c (EuclideanSpace.single j 1) = EuclideanSpace.single (c j) 1 from
    LinearIsometry.piLpExtendByZero_apply_single c j 1]
  ext i
  change ((A.submatrix id c) *ᵥ Pi.single j 1) i = (A *ᵥ Pi.single (c j) 1) i
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one]
  rfl

theorem matrix_column_restriction_singular_le {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] (c : ν ↪ κ) (A : Matrix ι κ ℂ) (n : ℕ) :
    matrixSingularValues (A.submatrix id c) n ≤ matrixSingularValues A n := by
  rw [matrixSingularValues, to_euclidean_lin_column_restriction]
  exact singular_values_domain_isometry_le A.toEuclideanLin (euclideanCoordinateEmbedding c) n

theorem matrix_submatrix_embedding_singular_le {ι ι' κ κ' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ']
    (r : ι ↪ ι') (c : κ ↪ κ') (A : Matrix ι' κ' ℂ) (n : ℕ) :
    matrixSingularValues (A.submatrix r c) n ≤ matrixSingularValues A n := by
  change matrixSingularValues ((A.submatrix r id).submatrix id c) n ≤ _
  apply (matrix_column_restriction_singular_le c (A.submatrix r id) n).trans
  rw [matrixSingularValues, to_euclidean_lin_row_restriction]
  exact singular_values_coordinate_restriction_le r A.toEuclideanLin n

theorem matrix_singular_reindex_equiv {ι ι' κ κ' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ']
    (r : ι ≃ ι') (c : κ ≃ κ') (A : Matrix ι' κ' ℂ) (n : ℕ) :
    matrixSingularValues (A.submatrix r c) n = matrixSingularValues A n := by
  have h₁ : matrixSingularValues (A.submatrix r c) n ≤ matrixSingularValues A n :=
    matrix_submatrix_embedding_singular_le r.toEmbedding c.toEmbedding A n
  have h₂ : matrixSingularValues ((A.submatrix r c).submatrix r.symm c.symm) n ≤
      matrixSingularValues (A.submatrix r c) n :=
    matrix_submatrix_embedding_singular_le r.symm.toEmbedding c.symm.toEmbedding (A.submatrix r c) n
  have hBack : (A.submatrix r c).submatrix r.symm c.symm = A := by ext i j; simp
  rw [hBack] at h₂
  exact le_antisymm h₁ h₂

theorem column_restriction_operator_norm_le {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (c : ν ↪ κ) (A : Matrix ι κ ℂ) :
    ‖A.submatrix id c‖ ≤ ‖A‖ := by
  let S := (A.submatrix id c).toEuclideanLin.toContinuousLinearMap
  let T := A.toEuclideanLin.toContinuousLinearMap
  change ‖S‖ ≤ ‖T‖
  apply S.opNorm_le_bound (norm_nonneg _)
  intro x
  have hEq := congrArg (fun f : EuclideanSpace ℂ ν →ₗ[ℂ] EuclideanSpace ℂ ι => f x)
    (to_euclidean_lin_column_restriction c A)
  change S x = T (euclideanCoordinateEmbedding c x) at hEq
  rw [hEq]
  calc
    _ ≤ ‖T‖ * ‖euclideanCoordinateEmbedding c x‖ := T.le_opNorm _
    _ = _ := by rw [(euclideanCoordinateEmbedding c).norm_map]

theorem matrix_submatrix_embedding_operator_norm_le {ι ι' κ κ' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ']
    (r : ι ↪ ι') (c : κ ↪ κ') (A : Matrix ι' κ' ℂ) : ‖A.submatrix r c‖ ≤ ‖A‖ := by
  change ‖(A.submatrix r id).submatrix id c‖ ≤ _
  exact (column_restriction_operator_norm_le c (A.submatrix r id)).trans (row_restriction_operator_norm_le r A)

theorem matrix_operator_norm_reindex_equiv {ι ι' κ κ' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ']
    (r : ι ≃ ι') (c : κ ≃ κ') (A : Matrix ι' κ' ℂ) : ‖A.submatrix r c‖ = ‖A‖ := by
  have h₁ : ‖A.submatrix r c‖ ≤ ‖A‖ := matrix_submatrix_embedding_operator_norm_le r.toEmbedding c.toEmbedding A
  have h₂ : ‖(A.submatrix r c).submatrix r.symm c.symm‖ ≤ ‖A.submatrix r c‖ :=
    matrix_submatrix_embedding_operator_norm_le r.symm.toEmbedding c.symm.toEmbedding (A.submatrix r c)
  have hBack : (A.submatrix r c).submatrix r.symm c.symm = A := by ext i j; simp
  rw [hBack] at h₂
  exact le_antisymm h₁ h₂

end PeriodicBands
