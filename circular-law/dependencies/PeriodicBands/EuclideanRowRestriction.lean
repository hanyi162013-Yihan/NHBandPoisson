module

public import PeriodicBands.EuclideanMatrixAlgebra
public import PeriodicBands.SingularValueDomainCompression

/-! # Exact matrix row deletion and its adjoint isometric embedding -/

@[expose] public section
noncomputable section
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem to_euclidean_lin_apply_entry {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) (i : ι) :
    A.toEuclideanLin x i = ∑ j, A i j * x j := rfl

theorem to_euclidean_lin_row_restriction {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] (r : ι ↪ κ) (A : Matrix κ ν ℂ) :
    (A.submatrix r id).toEuclideanLin = euclideanCoordinateRestriction r ∘ₗ A.toEuclideanLin := by
  ext x i
  rfl

def euclideanCoordinateEmbedding {ι κ : Type*} [Fintype ι] [Fintype κ] (r : ι ↪ κ) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ κ :=
  LinearIsometry.piLpExtendByZero 2 ℂ ℂ r

theorem coordinate_restriction_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (r : ι ↪ κ) :
    (euclideanCoordinateRestriction r).adjoint = (euclideanCoordinateEmbedding r).toLinearMap := by
  apply (EuclideanSpace.basisFun ι ℂ).toBasis.ext
  intro i
  apply ext_inner_left ℂ
  intro y
  rw [LinearMap.adjoint_inner_right]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change ⟪euclideanCoordinateRestriction r y, EuclideanSpace.single i 1⟫ =
    ⟪y, euclideanCoordinateEmbedding r (EuclideanSpace.single i 1)⟫
  rw [show euclideanCoordinateEmbedding r (EuclideanSpace.single i 1) = EuclideanSpace.single (r i) 1 from
    LinearIsometry.piLpExtendByZero_apply_single r i 1]
  simp [euclideanCoordinateRestriction, EuclideanSpace.inner_single_right]

theorem row_restriction_adjoint_factor {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (r : ι ↪ κ) (A : Matrix κ ν ℂ) :
    (A.submatrix r id).toEuclideanLin.adjoint =
      A.toEuclideanLin.adjoint ∘ₗ (euclideanCoordinateEmbedding r).toLinearMap := by
  rw [to_euclidean_lin_row_restriction, LinearMap.adjoint_comp, coordinate_restriction_adjoint]

theorem row_restriction_adjoint_singular_values_le {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (r : ι ↪ κ) (A : Matrix κ ν ℂ) (i : ℕ) :
    (A.submatrix r id).toEuclideanLin.adjoint.singularValues i ≤ A.toEuclideanLin.adjoint.singularValues i := by
  rw [row_restriction_adjoint_factor]
  exact singular_values_domain_isometry_le _ _ i

end PeriodicBands
