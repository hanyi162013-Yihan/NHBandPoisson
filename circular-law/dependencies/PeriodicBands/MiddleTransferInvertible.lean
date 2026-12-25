module

public import PeriodicBands.ForwardMiddleImages
public import PeriodicBands.FrameGramLogVolume

/-! # Endpoint pivots make the actual middle transfer and its output frame injective -/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

def freshMiddleInverse {w : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ) :
    Matrix (Fin w ⊕ Fin w) (Fin w ⊕ Fin w) ℂ :=
  Matrix.fromBlocks (-(C⁻¹ * (Z - z • 1))) (-(C⁻¹ * B)) 1 0

theorem fresh_middle_inverse_left {w : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (hB : IsUnit B) (hC : IsUnit C) :
    freshMiddleInverse B C Z z * freshMiddleTransfer B C Z z = 1 := by
  have hBB := Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det _).mp hB)
  have hCC := Matrix.nonsing_inv_mul C ((Matrix.isUnit_iff_isUnit_det _).mp hC)
  have hCancel (A : Matrix (Fin w) (Fin w) ℂ) : C⁻¹ * B * (B⁻¹ * A) = C⁻¹ * A := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBB, Matrix.one_mul]
  simp only [freshMiddleInverse, freshMiddleTransfer, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, Matrix.zero_mul, zero_add,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, hCancel, hCC, neg_add_cancel]
  simp

theorem fresh_middle_transfer_isUnit {w : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (hB : IsUnit B) (hC : IsUnit C) : IsUnit (freshMiddleTransfer B C Z z) := by
  have hDet := congrArg Matrix.det (fresh_middle_inverse_left B C Z z hB hC)
  rw [Matrix.det_mul, Matrix.det_one] at hDet
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact isUnit_iff_ne_zero.mpr (by intro h; rw [h, mul_zero] at hDet; exact zero_ne_one hDet)

theorem unit_image_frame_gram_posDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (T : Matrix ι ι ℂ) (hT : IsUnit T)
    (H : Matrix ι κ ℂ) (hH : H.conjTranspose * H = 1) :
    ((T * H).conjTranspose * (T * H)).PosDef := by
  have hInv := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  apply frame_gram_posDef_of_left_inverse (T * H) (H.conjTranspose * T⁻¹)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹, hInv, Matrix.one_mul, hH]

theorem two_middle_output_split_gram_posDef {w r : ℕ}
    (B₁ C₁ Z₁ B₂ C₂ Z₂ : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (hB₁ : IsUnit B₁) (hC₁ : IsUnit C₁) (hB₂ : IsUnit B₂) (hC₂ : IsUnit C₂)
    (H₁ H₂ : Matrix (Fin w) (Fin r) ℂ) (hH : H₁.conjTranspose * H₁ + H₂.conjTranspose * H₂ = 1) :
    let X := freshMiddleLowerImage B₁ C₁ Z₁ z H₁ H₂
    let Y := freshMiddleLowerImage B₂ C₂ Z₂ z H₂ X
    (X.conjTranspose * X + Y.conjTranspose * Y).PosDef := by
  have hUnit := (fresh_middle_transfer_isUnit B₂ C₂ Z₂ z hB₂ hC₂).mul
    (fresh_middle_transfer_isUnit B₁ C₁ Z₁ z hB₁ hC₁)
  have hFrame : (Matrix.fromRows H₁ H₂).conjTranspose * Matrix.fromRows H₁ H₂ = 1 := by
    simpa only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows] using hH
  have h := unit_image_frame_gram_posDef _ hUnit _ hFrame
  rw [two_middle_word_frame_image] at h
  simpa only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows] using h

end PeriodicBands
