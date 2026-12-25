module

public import PeriodicBands.EuclideanRowRestriction
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Deterministic row deletion decreases the actual Euclidean operator norm -/

@[expose] public section
noncomputable section
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem row_restriction_operator_norm_le {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (e : ι ↪ κ) (A : Matrix κ ν ℂ) :
    ‖A.submatrix e id‖ ≤ ‖A‖ := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  let S := (A.submatrix e id).toEuclideanLin.toContinuousLinearMap
  change ‖S‖ ≤ ‖T‖
  apply S.opNorm_le_bound (norm_nonneg _)
  intro x
  have hMap := congrArg (fun f : EuclideanSpace ℂ ν →ₗ[ℂ] EuclideanSpace ℂ ι => f x)
    (to_euclidean_lin_row_restriction e A)
  change S x = euclideanCoordinateRestriction e (T x) at hMap
  rw [hMap]
  exact (euclidean_coordinate_restriction_norm_le e (T x)).trans (T.le_opNorm x)

end PeriodicBands
