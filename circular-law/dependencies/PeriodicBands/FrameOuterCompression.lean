module

public import PeriodicBands.FrameExteriorCoordinates

/-! # Compression of a rank-one Hermitian matrix through an actual frame -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

theorem frame_conjugate_row_action {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℂ) (x : Fin d → ℂ) :
    (fun i => star (x i)) ᵥ* Q = fun j => star ((Q.conjTranspose *ᵥ x) j) := by
  funext j
  simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul, star_star]

theorem frame_outer_compression {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℂ) (x : Fin d → ℂ) :
    Q.conjTranspose * Matrix.vecMulVec x (fun i => star (x i)) * Q =
      Matrix.vecMulVec (Q.conjTranspose *ᵥ x) (fun j => star ((Q.conjTranspose *ᵥ x) j)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, frame_conjugate_row_action]

end PeriodicBands
