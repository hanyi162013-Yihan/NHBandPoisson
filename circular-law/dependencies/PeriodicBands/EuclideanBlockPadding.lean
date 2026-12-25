module

public import PeriodicBands.EuclideanRowRestriction
public import PeriodicBands.SingularValueCompositionBounds
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block

/-! # Isometric padding of a matrix into a coarse block

The four blocks are represented as maps on one common Euclidean space.
Restriction and zero extension give their norm and singular-value bounds.
-/

@[expose] public section
noncomputable section
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem euclidean_coordinate_embedding_apply_image {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι ↪ κ) (x : EuclideanSpace ℂ ι) (i : ι) :
    euclideanCoordinateEmbedding r x (r i) = x i := by
  change Function.extend r (WithLp.ofLp x) 0 (r i) = x i
  exact r.injective.extend_apply _ _ i

theorem euclidean_coordinate_embedding_apply_outside {ι κ : Type*} [Fintype ι] [Fintype κ]
    (r : ι ↪ κ) (x : EuclideanSpace ℂ ι) (j : κ) (hj : j ∉ Set.range r) :
    euclideanCoordinateEmbedding r x j = 0 :=
  LinearIsometry.piLpExtendByZero_apply_eq_zero hj x

def euclideanMatrixPadding {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [DecidableEq κ]
    (r : ι ↪ ι') (c : κ ↪ κ') (A : Matrix ι κ ℂ) :
    EuclideanSpace ℂ κ' →ₗ[ℂ] EuclideanSpace ℂ ι' :=
  (euclideanCoordinateEmbedding r).toLinearMap ∘ₗ A.toEuclideanLin ∘ₗ euclideanCoordinateRestriction c

theorem euclidean_matrix_padding_norm_le {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [DecidableEq κ]
    (r : ι ↪ ι') (c : κ ↪ κ') (A : Matrix ι κ ℂ) :
    ‖(euclideanMatrixPadding r c A).toContinuousLinearMap‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  change ‖euclideanCoordinateEmbedding r (A.toEuclideanLin (euclideanCoordinateRestriction c x))‖ ≤ _
  rw [(euclideanCoordinateEmbedding r).norm_map]
  exact (A.toEuclideanLin.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (euclidean_coordinate_restriction_norm_le c x) (norm_nonneg _))

theorem euclidean_matrix_padding_singular_le {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [DecidableEq κ]
    (r : ι ↪ ι') (c : κ ↪ κ') (A : Matrix ι κ ℂ) (i : ℕ) :
    (euclideanMatrixPadding r c A).singularValues i ≤ matrixSingularValues A i := by
  apply (singular_value_postcomp_contraction_le _ (euclideanCoordinateEmbedding r).toLinearMap
    (fun x => ((euclideanCoordinateEmbedding r).norm_map x).le) i).trans
  exact singular_value_precomp_contraction_le A.toEuclideanLin (euclideanCoordinateRestriction c)
    (euclidean_coordinate_restriction_norm_le c) i

theorem to_euclidean_lin_fromBlocks {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    (Matrix.fromBlocks A B C D).toEuclideanLin =
      euclideanMatrixPadding Function.Embedding.inl Function.Embedding.inl A +
      euclideanMatrixPadding Function.Embedding.inl Function.Embedding.inr B +
      euclideanMatrixPadding Function.Embedding.inr Function.Embedding.inl C +
      euclideanMatrixPadding Function.Embedding.inr Function.Embedding.inr D := by
  ext x i
  cases i with
  | inl i =>
      have hLeft (y : EuclideanSpace ℂ ι) :
          euclideanCoordinateEmbedding (Function.Embedding.inl : ι ↪ ι ⊕ κ) y (Sum.inl i) = y i :=
        euclidean_coordinate_embedding_apply_image (Function.Embedding.inl : ι ↪ ι ⊕ κ) y i
      simp only [to_euclidean_lin_apply_entry, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, LinearMap.add_apply, WithLp.ofLp_add, Pi.add_apply, euclideanMatrixPadding,
        LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
      rw [hLeft, hLeft,
        euclidean_coordinate_embedding_apply_outside _ _ _ (by simp),
        euclidean_coordinate_embedding_apply_outside _ _ _ (by simp)]
      simp only [add_zero]
      rfl
  | inr i =>
      have hRight (y : EuclideanSpace ℂ κ) :
          euclideanCoordinateEmbedding (Function.Embedding.inr : κ ↪ ι ⊕ κ) y (Sum.inr i) = y i :=
        euclidean_coordinate_embedding_apply_image (Function.Embedding.inr : κ ↪ ι ⊕ κ) y i
      simp only [to_euclidean_lin_apply_entry, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, LinearMap.add_apply, WithLp.ofLp_add, Pi.add_apply, euclideanMatrixPadding,
        LinearMap.comp_apply, LinearIsometry.coe_toLinearMap]
      rw [euclidean_coordinate_embedding_apply_outside _ _ _ (by simp),
        euclidean_coordinate_embedding_apply_outside _ _ _ (by simp),
        hRight, hRight]
      simp only [zero_add]
      rfl

theorem fromBlocks_operator_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) :
    ‖Matrix.fromBlocks A B C D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, to_euclidean_lin_fromBlocks]
  simp only [map_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (euclidean_matrix_padding_norm_le _ _ A)
        (euclidean_matrix_padding_norm_le _ _ B))) (euclidean_matrix_padding_norm_le _ _ C)))
    (euclidean_matrix_padding_norm_le _ _ D))

end PeriodicBands
