module

public import PeriodicBands.SingleRowFrameIncrement
public import PeriodicBands.WeightedCoisometry

/-! # The first-coordinate and row covectors of an orthonormal frame are contractions -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

theorem orthonormal_frame_adjoint_contracts {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℂ)
    (hQ : Q.conjTranspose * Q = 1) (x : EuclideanSpace ℂ (Fin d)) :
    ‖Q.conjTranspose.toEuclideanLin x‖ ≤ ‖x‖ := by
  have hNorm : ‖Q.conjTranspose‖ ≤ 1 := coisometry_norm_le_one Q.conjTranspose (by
    simpa only [Matrix.conjTranspose_conjTranspose] using hQ)
  have h := Q.conjTranspose.l2_opNorm_mulVec x
  exact h.trans ((mul_le_mul_of_nonneg_right hNorm (norm_nonneg x)).trans_eq (one_mul _))

theorem frame_first_covector_le_one {n r : ℕ} (Q : Matrix (Fin (n + 1)) (Fin r) ℂ)
    (hQ : Q.conjTranspose * Q = 1) : ‖frameFirstCovector Q‖ ≤ 1 := by
  have h := orthonormal_frame_adjoint_contracts Q hQ (EuclideanSpace.single 0 1)
  have hS : ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)‖ = 1 := by simp
  change ‖frameFirstCovector Q‖ ≤ ‖EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℂ)‖ at h
  rw [hS] at h
  exact h

theorem frame_row_covector_norm_le {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℂ)
    (hQ : Q.conjTranspose * Q = 1) (a : Fin d → ℂ) :
    ‖frameRowCovector Q a‖ ^ 2 ≤ ∑ i, ‖a i‖ ^ 2 := by
  have h := orthonormal_frame_adjoint_contracts Q hQ (WithLp.toLp 2 (fun i => star (a i)))
  have hSq := pow_le_pow_left₀ (norm_nonneg _) h 2
  have hR : ‖WithLp.toLp 2 (fun i => star (a i))‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [norm_star]
  rw [hR] at hSq
  exact hSq

end PeriodicBands
