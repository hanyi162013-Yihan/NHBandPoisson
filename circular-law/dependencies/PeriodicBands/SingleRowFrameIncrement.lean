module

public import PeriodicBands.CompanionRowTransfer
public import PeriodicBands.FrameTwoRankCompression

/-! # The exact determinant-cleared single-row volume increment on an orthonormal frame -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2200000

def frameFirstCovector {n r : ℕ} (Q : Matrix (Fin (n + 1)) (Fin r) ℂ) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 (Q.conjTranspose *ᵥ (Pi.single 0 (1 : ℂ)))

def frameRowCovector {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℂ) (a : Fin d → ℂ) : EuclideanSpace ℂ (Fin r) :=
  WithLp.toLp 2 (Q.conjTranspose *ᵥ (fun i => star (a i)))

theorem frame_row_covector_inverse_scale {d r : ℕ} (Q : Matrix (Fin d) (Fin r) ℂ)
    (a : Fin d → ℂ) (β : ℂ) :
    frameRowCovector Q (fun i => β⁻¹ * a i) = star β⁻¹ • frameRowCovector Q a := by
  ext j
  simp [frameRowCovector, Matrix.mulVec, dotProduct, star_mul, Finset.mul_sum, mul_assoc, mul_left_comm]
  apply Finset.sum_congr rfl
  intro i hi
  ring

theorem one_row_companion_frame_norm {n r : ℕ} (a : Fin (n + 1) → ℂ) (β : ℂ)
    (Q : Matrix (Fin (n + 1)) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    ‖(compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 =
      (1 - ‖frameFirstCovector Q‖ ^ 2) * (1 + ‖frameRowCovector Q (fun i => β⁻¹ * a i)‖ ^ 2) +
        ‖inner ℂ (frameFirstCovector Q) (frameRowCovector Q (fun i => β⁻¹ * a i))‖ ^ 2 := by
  have hX : (fun i : Fin (n + 1) => star ((Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) i)) =
      (Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) := by funext i; simp [Pi.single_apply]
  have hT : (oneRowCompanion a β).conjTranspose * oneRowCompanion a β =
      1 - Matrix.vecMulVec (Pi.single 0 (1 : ℂ)) (fun i => star ((Pi.single 0 (1 : ℂ) : Fin (n + 1) → ℂ) i)) +
        Matrix.vecMulVec (fun i => star (β⁻¹ * a i)) (fun j => star (star (β⁻¹ * a j))) := by
    simp only [star_star, hX]
    exact one_row_companion_gram a β
  exact frame_two_outer_exterior_norm (oneRowCompanion a β) Q hQ (Pi.single 0 (1 : ℂ))
    (fun i => star (β⁻¹ * a i)) hT

theorem one_row_cleared_frame_increment {n r : ℕ} (a : Fin (n + 1) → ℂ) (β : ℂ) (hβ : β ≠ 0)
    (Q : Matrix (Fin (n + 1)) (Fin r) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    ‖(β • compound r (oneRowCompanion a β)).toEuclideanLin (frameExteriorVector Q)‖ ^ 2 =
      (1 - ‖frameFirstCovector Q‖ ^ 2) * ‖β‖ ^ 2 +
        (1 - ‖frameFirstCovector Q‖ ^ 2) * ‖frameRowCovector Q a‖ ^ 2 +
          ‖inner ℂ (frameFirstCovector Q) (frameRowCovector Q a)‖ ^ 2 := by
  rw [matrix_smul_euclidean_action, norm_smul, mul_pow, one_row_companion_frame_norm a β Q hQ,
    frame_row_covector_inverse_scale, norm_smul, norm_star, norm_inv, mul_pow,
    inner_smul_right, norm_mul, norm_star, norm_inv, mul_pow]
  have hN : ‖β‖ ≠ 0 := norm_ne_zero_iff.mpr hβ
  field_simp
  <;> ring

end PeriodicBands
