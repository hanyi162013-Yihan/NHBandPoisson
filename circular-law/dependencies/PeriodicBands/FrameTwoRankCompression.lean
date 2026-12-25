module

public import PeriodicBands.FrameOuterCompression
public import PeriodicBands.RankTwoGramDeterminant

/-! # The actual compressed transfer Gram matrix reduces to two vectors in the input frame -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

theorem frame_two_outer_gram {d r : ℕ} (T : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin d) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) (x y : Fin d → ℂ)
    (hT : T.conjTranspose * T = 1 - Matrix.vecMulVec x (fun i => star (x i)) +
      Matrix.vecMulVec y (fun i => star (y i))) :
    (T * Q).conjTranspose * (T * Q) =
      1 - Matrix.vecMulVec (Q.conjTranspose *ᵥ x) (fun j => star ((Q.conjTranspose *ᵥ x) j)) +
        Matrix.vecMulVec (Q.conjTranspose *ᵥ y) (fun j => star ((Q.conjTranspose *ᵥ y) j)) := by
  calc
    _ = Q.conjTranspose * (T.conjTranspose * T) * Q := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hT, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.sub_mul,
        hQ, frame_outer_compression, frame_outer_compression]

theorem frame_two_outer_exterior_norm {d r : ℕ} (T : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin d) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) (x y : Fin d → ℂ)
    (hT : T.conjTranspose * T = 1 - Matrix.vecMulVec x (fun i => star (x i)) +
      Matrix.vecMulVec y (fun i => star (y i))) :
    ‖(compound r T).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 =
      (1 - ‖WithLp.toLp 2 (Q.conjTranspose *ᵥ x)‖ ^ 2) *
        (1 + ‖WithLp.toLp 2 (Q.conjTranspose *ᵥ y)‖ ^ 2) +
          ‖inner ℂ (WithLp.toLp 2 (Q.conjTranspose *ᵥ x)) (WithLp.toLp 2 (Q.conjTranspose *ᵥ y))‖ ^ 2 := by
  rw [compound_frame_exterior_vector, frame_exterior_norm_square, frame_two_outer_gram T Q hQ x y hT]
  exact two_outer_gram_det_re (WithLp.toLp 2 (Q.conjTranspose *ᵥ x)) (WithLp.toLp 2 (Q.conjTranspose *ᵥ y))

end PeriodicBands
