module

public import PeriodicBands.EuclideanMatrixAlgebra

/-! # Exact Euclidean isometries for arbitrary finite complex orthonormal matrix columns -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem matrix_orthonormal_columns_inner {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Q : Matrix ι κ ℂ) (hQ : Q.conjTranspose * Q = 1) (u v : EuclideanSpace ℂ κ) :
    inner ℂ (Q.toEuclideanLin u) (Q.toEuclideanLin v) = inner ℂ u v := by
  have hGram : Q.toEuclideanLin.adjoint ∘ₗ Q.toEuclideanLin = LinearMap.id := by
    rw [← to_euclidean_lin_adjoint_self, hQ, to_euclidean_lin_one]
  have h : Q.toEuclideanLin.adjoint (Q.toEuclideanLin v) = v := congrArg (fun f => f v) hGram
  rw [← LinearMap.adjoint_inner_right Q.toEuclideanLin u (Q.toEuclideanLin v), h]

theorem matrix_orthonormal_columns_norm {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (Q : Matrix ι κ ℂ) (hQ : Q.conjTranspose * Q = 1) (u : EuclideanSpace ℂ κ) :
    ‖Q.toEuclideanLin u‖ = ‖u‖ :=
  (LinearMap.norm_map_iff_inner_map_map Q.toEuclideanLin).mpr (matrix_orthonormal_columns_inner Q hQ) u

theorem matrix_orthonormal_square_right_inverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι ℂ) (hQ : Q.conjTranspose * Q = 1) : Q * Q.conjTranspose = 1 := by
  exact mul_eq_one_comm.mp hQ

end PeriodicBands
