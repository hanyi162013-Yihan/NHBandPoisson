module

public import PeriodicBands.MiddleTransferInvertible

/-! # Arbitrary injective incoming frames retain their full column rank -/

@[expose] public section
noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem unit_image_injective_gram_posDef {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (T : Matrix ι ι ℂ) (hT : IsUnit T)
    (H : Matrix ι κ ℂ) (hH : (H.conjTranspose * H).PosDef) :
    ((T * H).conjTranspose * (T * H)).PosDef := by
  have hInvT := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det _).mp hT)
  have hInvG := Matrix.nonsing_inv_mul (H.conjTranspose * H) ((Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit)
  apply frame_gram_posDef_of_left_inverse (T * H) ((H.conjTranspose * H)⁻¹ * H.conjTranspose * T⁻¹)
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc T⁻¹, hInvT, Matrix.one_mul, Matrix.mul_assoc]
  exact hInvG

theorem fresh_middle_image_split_gram_posDef {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ) (hB : IsUnit B) (hC : IsUnit C)
    (Q X : Matrix (Fin w) (Fin r) ℂ) (hInput : (Q.conjTranspose * Q + X.conjTranspose * X).PosDef) :
    (X.conjTranspose * X +
      (freshMiddleLowerImage B C Z z Q X).conjTranspose * freshMiddleLowerImage B C Z z Q X).PosDef := by
  have hGram : ((Matrix.fromRows Q X).conjTranspose * Matrix.fromRows Q X).PosDef := by
    simpa only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows] using hInput
  have h := unit_image_injective_gram_posDef _ (fresh_middle_transfer_isUnit B C Z z hB hC) _ hGram
  rw [fresh_middle_frame_image] at h
  simpa only [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows] using h

end PeriodicBands
