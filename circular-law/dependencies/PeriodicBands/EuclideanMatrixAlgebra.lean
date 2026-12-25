module

public import PeriodicBands.SingularValueComparison
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # Rectangular Euclidean matrix maps and their algebra -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem to_euclidean_lin_mul {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (A : Matrix ι κ ℂ) (B : Matrix κ ν ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_mul _ _ _ A B

theorem to_euclidean_lin_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℂ).toEuclideanLin = LinearMap.id := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_one _

theorem to_euclidean_lin_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    LinearMap.trace ℂ (EuclideanSpace ℂ ι) A.toEuclideanLin = A.trace := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.trace_toLin_eq A _

theorem to_euclidean_lin_adjoint_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    (A.conjTranspose * A).toEuclideanLin = A.toEuclideanLin.adjoint ∘ₗ A.toEuclideanLin := by
  rw [to_euclidean_lin_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

theorem to_euclidean_lin_self_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    (A * A.conjTranspose).toEuclideanLin = A.toEuclideanLin ∘ₗ A.toEuclideanLin.adjoint := by
  rw [to_euclidean_lin_mul, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

def matrixSingularValues {ι κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    (A : Matrix ι κ ℂ) : ℕ → ℝ := A.toEuclideanLin.singularValues

end PeriodicBands
