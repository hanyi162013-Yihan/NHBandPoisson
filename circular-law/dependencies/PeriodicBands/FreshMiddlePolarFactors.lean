module

public import PeriodicBands.FreshPolarShiftBudget

/-! # The D.21 identities for the actual positive polar factors -/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

def actualMiddlePolarShift {w r : ℕ} (B C : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  freshMiddlePolarShift C P (framePolarIsometry Q) R
    (framePolarIsometry (B⁻¹.conjTranspose * S)) (framePolarFactor Q)
      (framePolarFactor (B⁻¹.conjTranspose * S)) z

def actualMiddlePolarCompression {w r : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  (framePolarIsometry (B⁻¹.conjTranspose * S)).conjTranspose * Z * framePolarIsometry Q +
    actualMiddlePolarShift B C z P Q R S

def middlePolarNumerator {w r : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (R S : Matrix (Fin w) (Fin r) ℂ) : Matrix (Fin w ⊕ Fin w) (Fin r) ℂ :=
  Matrix.fromRows (-(C.conjTranspose * framePolarIsometry (B⁻¹.conjTranspose * S)))
    (R * (framePolarFactor (B⁻¹.conjTranspose * S))⁻¹ -
      (Z - z • 1).conjTranspose * framePolarIsometry (B⁻¹.conjTranspose * S))

theorem fresh_middle_actual_overlap {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hQ : (Q.conjTranspose * Q).PosDef) (hS : (S.conjTranspose * S).PosDef) :
    (Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B C Z z * Matrix.fromRows P Q =
      -(framePolarFactor (B⁻¹.conjTranspose * S) * actualMiddlePolarCompression B C Z z P Q R S * framePolarFactor Q) := by
  have hH := transformed_frame_gram_posDef B S hB hS
  exact fresh_middle_polar_overlap_D21 B C Z z P Q R S _ _ _ _
    (framePolarFactor_posDef Q hQ).isUnit (framePolarFactor_posDef _ hH).isUnit
    (framePolarFactor_posDef _ hH).isHermitian (frame_polar_decomposition Q hQ).symm
    (frame_polar_decomposition _ hH).symm

theorem fresh_middle_actual_adjoint_factor {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hS : (S.conjTranspose * S).PosDef) :
    (freshMiddleTransfer B C Z z).conjTranspose * Matrix.fromRows R S =
      middlePolarNumerator B C Z z R S * framePolarFactor (B⁻¹.conjTranspose * S) := by
  have hH := transformed_frame_gram_posDef B S hB hS
  exact fresh_middle_polar_adjoint_factor B C Z z R S _ _
    (framePolarFactor_posDef _ hH).isUnit (frame_polar_decomposition _ hH).symm

theorem norm_det_matrix_neg {r : ℕ} (D : Matrix (Fin r) (Fin r) ℂ) : ‖(-D).det‖ = ‖D.det‖ := by
  rw [Matrix.det_neg, norm_mul, norm_pow]
  simp

theorem fresh_middle_actual_overlap_determinant {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hQ : (Q.conjTranspose * Q).PosDef) (hS : (S.conjTranspose * S).PosDef) :
    ‖((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B C Z z * Matrix.fromRows P Q).det‖ =
      ‖(framePolarFactor (B⁻¹.conjTranspose * S)).det‖ *
        ‖(actualMiddlePolarCompression B C Z z P Q R S).det‖ * ‖(framePolarFactor Q).det‖ := by
  rw [fresh_middle_actual_overlap B C Z z P Q R S hB hQ hS, norm_det_matrix_neg,
    Matrix.det_mul, Matrix.det_mul, norm_mul, norm_mul]

end PeriodicBands
