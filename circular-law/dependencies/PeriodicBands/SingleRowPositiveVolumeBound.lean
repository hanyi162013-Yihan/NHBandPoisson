module

public import PeriodicBands.OrthonormalFrameCovector

/-! # Positive row energy bounds the actual determinant-cleared decomposable volume increment -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2200000

theorem one_row_frame_increment_lower_projection {n r : ℕ} (a : Fin (n + 1) → ℂ) (β : ℂ) (hβ : β ≠ 0)
    (Q : Matrix (Fin (n + 1)) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    (1 - ‖frameFirstCovector Q‖ ^ 2) * ‖frameRowCovector Q a‖ ^ 2 ≤
      ‖(β • compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 := by
  have hFirst := frame_first_covector_le_one Q hQ
  have hGap : 0 ≤ 1 - ‖frameFirstCovector Q‖ ^ 2 := by nlinarith [norm_nonneg (frameFirstCovector Q)]
  rw [one_row_cleared_frame_increment a β hβ Q hQ]
  nlinarith [mul_nonneg hGap (sq_nonneg ‖β‖), sq_nonneg ‖inner ℂ (frameFirstCovector Q) (frameRowCovector Q a)‖]

theorem one_row_frame_increment_energy_upper {n r : ℕ} (a : Fin (n + 1) → ℂ) (β : ℂ) (hβ : β ≠ 0)
    (Q : Matrix (Fin (n + 1)) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    ‖(β • compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 ≤
      ‖β‖ ^ 2 + ∑ i, ‖a i‖ ^ 2 := by
  have hFirst := frame_first_covector_le_one Q hQ
  have hP0 := sq_nonneg ‖frameFirstCovector Q‖
  have hGap : 0 ≤ 1 - ‖frameFirstCovector Q‖ ^ 2 := by nlinarith [norm_nonneg (frameFirstCovector Q)]
  have hInner := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ)
    (frameFirstCovector Q) (frameRowCovector Q a)) 2
  rw [mul_pow] at hInner
  have hRow := frame_row_covector_norm_le Q hQ a
  rw [one_row_cleared_frame_increment a β hβ Q hQ]
  nlinarith [mul_nonneg hP0 (sq_nonneg ‖β‖)]

end PeriodicBands
