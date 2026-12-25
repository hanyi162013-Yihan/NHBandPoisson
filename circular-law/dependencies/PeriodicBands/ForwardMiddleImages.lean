module

public import PeriodicBands.ForwardRefreshCoordinates
public import PeriodicBands.ScalarChronologicalExterior

/-! # Actual two-half scalar words satisfy the forward-refresh panel equation -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def freshMiddleLowerImage {w r : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q : Matrix (Fin w) (Fin r) ℂ) : Matrix (Fin w) (Fin r) ℂ :=
  -(B⁻¹ * C * P) - B⁻¹ * (Z - z • 1) * Q

theorem fresh_middle_frame_image {w r : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q : Matrix (Fin w) (Fin r) ℂ) :
    freshMiddleTransfer B C Z z * Matrix.fromRows P Q = Matrix.fromRows Q (freshMiddleLowerImage B C Z z P Q) :=
  fresh_middle_transfer_frame_product B C Z z P Q

theorem fresh_middle_lower_image_equation {w r : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q : Matrix (Fin w) (Fin r) ℂ) (hB : IsUnit B) :
    B * freshMiddleLowerImage B C Z z P Q + C * P + (Z - z • 1) * Q = 0 := by
  have hBB := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have hCancel (A : Matrix (Fin w) (Fin r) ℂ) : B * (B⁻¹ * A) = A := by rw [← Matrix.mul_assoc, hBB, Matrix.one_mul]
  unfold freshMiddleLowerImage
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, hCancel]
  abel

theorem two_middle_word_frame_image {w r : ℕ}
    (B₁ C₁ Z₁ B₂ C₂ Z₂ : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (H₁ H₂ : Matrix (Fin w) (Fin r) ℂ) :
    (freshMiddleTransfer B₂ C₂ Z₂ z * freshMiddleTransfer B₁ C₁ Z₁ z) * Matrix.fromRows H₁ H₂ =
      Matrix.fromRows (freshMiddleLowerImage B₁ C₁ Z₁ z H₁ H₂)
        (freshMiddleLowerImage B₂ C₂ Z₂ z H₂ (freshMiddleLowerImage B₁ C₁ Z₁ z H₁ H₂)) := by
  rw [Matrix.mul_assoc, fresh_middle_frame_image, fresh_middle_frame_image]

theorem two_scalar_middle_words_frame_image {w r : ℕ} (hw : 0 < w)
    (a₁ a₂ : Fin w → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (hRight₁ : ∀ i, a₁ i ⟨2 * w, by omega⟩ ≠ 0) (hRight₂ : ∀ i, a₂ i ⟨2 * w, by omega⟩ ≠ 0)
    (H₁ H₂ : Matrix (Fin w) (Fin r) ℂ) :
    ((scalarTransferPrefix a₂ z w * scalarTransferPrefix a₁ z w).submatrix
        (scalarTwoBlockIndexEquiv w) (scalarTwoBlockIndexEquiv w)) * Matrix.fromRows H₁ H₂ =
      Matrix.fromRows (freshMiddleLowerImage (scalarMiddleRightPanel a₁) (scalarMiddleLeftPanel a₁) (scalarMiddleSquare a₁) z H₁ H₂)
        (freshMiddleLowerImage (scalarMiddleRightPanel a₂) (scalarMiddleLeftPanel a₂) (scalarMiddleSquare a₂) z H₂
          (freshMiddleLowerImage (scalarMiddleRightPanel a₁) (scalarMiddleLeftPanel a₁) (scalarMiddleSquare a₁) z H₁ H₂)) := by
  rw [matrix_equiv_submatrix_mul, scalar_middle_word_identity_D20 hw a₁ z hRight₁,
    scalar_middle_word_identity_D20 hw a₂ z hRight₂]
  exact two_middle_word_frame_image _ _ _ _ _ _ _ _ _

end PeriodicBands
