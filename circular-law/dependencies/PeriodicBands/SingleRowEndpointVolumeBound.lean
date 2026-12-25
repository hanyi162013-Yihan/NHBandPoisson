module

public import PeriodicBands.SingleRowPositiveVolumeBound
public import PeriodicBands.IsometryResidualEnergy
public import PeriodicBands.EndpointLossAlgebra

/-! # The actual cleared decomposable volume has the endpoint lower bound of (2.5) -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2500000

theorem one_row_frame_endpoint_energy_lower {n r : ℕ} (a : Fin (n + 1) → ℂ) (β : ℂ) (hβ : β ≠ 0)
    (Q : Matrix (Fin (n + 1)) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    ‖a 0‖ ^ 2 * ‖β‖ ^ 2 ≤ (‖β‖ ^ 2 + ∑ i, ‖a i‖ ^ 2) *
      ‖(β • compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 := by
  let J := orthonormalFrameIsometry Q hQ
  let e : EuclideanSpace ℂ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let x : EuclideanSpace ℂ (Fin (n + 1)) := WithLp.toLp 2 (fun i => star (a i))
  have hJe : J.toContinuousLinearMap.adjoint e = frameFirstCovector Q := by
    rw [orthonormal_frame_isometry_adjoint]
    rfl
  have hJx : J.toContinuousLinearMap.adjoint x = frameRowCovector Q a := by
    rw [orthonormal_frame_isometry_adjoint]
    rfl
  have he : ‖e‖ = 1 := by simp [e]
  have hCoord : ‖inner ℂ e x‖ = ‖a 0‖ := by
    have hC := EuclideanSpace.basisFun_inner (Fin (n + 1)) ℂ x (0 : Fin (n + 1))
    rw [EuclideanSpace.basisFun_apply] at hC
    have hN := congrArg norm hC
    simpa only [e, x, norm_star] using hN
  have hX : ‖x‖ ^ 2 = ∑ i, ‖a i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [x, WithLp.ofLp_toLp, norm_star]
  have hResidual := isometry_residual_norm_sq J e
  rw [he, one_pow, hJe] at hResidual
  have hTriangle := isometry_coordinate_loss_triangle J e x
  rw [hJe, hJx, hCoord] at hTriangle
  have hGap : 0 ≤ 1 - ‖frameFirstCovector Q‖ ^ 2 := by
    rw [← hResidual]
    exact sq_nonneg _
  have hF : ‖inner ℂ (frameFirstCovector Q) (frameRowCovector Q a)‖ ^ 2 +
      ‖e - J (frameFirstCovector Q)‖ ^ 2 * ‖β‖ ^ 2 ≤
      ‖(β • compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 := by
    rw [hResidual, one_row_cleared_frame_increment a β hβ Q hQ]
    nlinarith [mul_nonneg hGap (sq_nonneg ‖frameRowCovector Q a‖)]
  have h := endpoint_energy_product_lower (β := ‖β‖) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hTriangle hF
  rw [hX] at h
  exact h

theorem one_row_frame_endpoint_volume_pos {n r : ℕ} (a : Fin (n + 1) → ℂ) (β : ℂ)
    (hα : a 0 ≠ 0) (hβ : β ≠ 0) (Q : Matrix (Fin (n + 1)) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    0 < ‖(β • compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 := by
  have h := one_row_frame_endpoint_energy_lower a β hβ Q hQ
  have hProduct : 0 < ‖a 0‖ ^ 2 * ‖β‖ ^ 2 := mul_pos
    (sq_pos_of_pos (norm_pos_iff.mpr hα)) (sq_pos_of_pos (norm_pos_iff.mpr hβ))
  have hS : 0 ≤ ‖β‖ ^ 2 + ∑ i, ‖a i‖ ^ 2 := by positivity
  by_contra hNot
  have hZero : ‖(β • compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 = 0 :=
    le_antisymm (le_of_not_gt hNot) (sq_nonneg _)
  rw [hZero, mul_zero] at h
  linarith

end PeriodicBands
