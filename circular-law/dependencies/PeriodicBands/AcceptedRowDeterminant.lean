module

public import PeriodicBands.AcceptedRowFrame
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Analysis.CStarAlgebra.Basic

/-! # A full accepted frame gives a genuine large row minor -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def orthonormalCoordinateMatrix {k : ℕ} (u : Fin k → EuclideanSpace ℂ (Fin k)) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => star ((u i) j)

theorem orthonormalCoordinateMatrix_unitary {k : ℕ} (u : Fin k → EuclideanSpace ℂ (Fin k))
    (hu : Orthonormal ℂ u) : orthonormalCoordinateMatrix u ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  simp only [orthonormalCoordinateMatrix, Matrix.star_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, star_star, Matrix.one_apply]
  have h := orthonormal_iff_ite.mp hu i j
  simpa only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm] using h

theorem orthonormalCoordinateMatrix_det_norm {k : ℕ} (u : Fin k → EuclideanSpace ℂ (Fin k))
    (hu : Orthonormal ℂ u) : ‖(orthonormalCoordinateMatrix u).det‖ = 1 := by
  exact CStarRing.norm_of_mem_unitary
    (Matrix.det_of_mem_unitary (orthonormalCoordinateMatrix_unitary u hu))

theorem AcceptedRowFrame.determinant_lower_bound {n k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {rows : Fin n → EuclideanSpace ℂ (Fin k)}
    {Q : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k)}
    (f : AcceptedRowFrame τ rows Q k) :
    τ ^ k ≤ ‖Matrix.det (fun i j : Fin k => (rows (f.selection i)) j)‖ := by
  let A : Matrix (Fin k) (Fin k) ℂ := fun i j => (rows (f.selection i)) j
  let P := orthonormalCoordinateMatrix f.unit
  let T := P * A.transpose
  have hT (i j : Fin k) : T i j = ⟪f.unit i, rows (f.selection j)⟫ := by
    dsimp only [T, P, A, orthonormalCoordinateMatrix, Matrix.mul_apply, Matrix.transpose_apply]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm]
  have hTri : T.IsUpperTriangular := by
    intro i j hij
    rw [hT]
    exact f.triangular j i hij
  have hNorm : ‖T.det‖ = ‖A.det‖ := by
    rw [Matrix.det_mul, norm_mul, orthonormalCoordinateMatrix_det_norm f.unit f.orthonormal,
      one_mul, Matrix.det_transpose]
  calc
    τ ^ k = ∏ _i : Fin k, τ := by simp
    _ ≤ ∏ i : Fin k, ‖T i i‖ := Finset.prod_le_prod₀ (fun _ _ => hτ)
      (fun i _ => by rw [hT]; exact f.diagonal i)
    _ = ‖T.det‖ := by rw [Matrix.det_of_isUpperTriangular hTri, norm_prod]
    _ = _ := hNorm

end PeriodicBands
