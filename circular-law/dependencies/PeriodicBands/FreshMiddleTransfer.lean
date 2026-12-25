module

public import PeriodicBands.PositiveOriginalTwoFrameTail
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # The exact middle-word transfer and its common polar factor -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

def freshMiddleTransfer {w : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ) :
    Matrix (Fin w ⊕ Fin w) (Fin w ⊕ Fin w) ℂ :=
  Matrix.fromBlocks 0 1 (-(B⁻¹ * C)) (-(B⁻¹ * (Z - z • 1)))

def freshMiddlePolarShift {w r : ℕ} (C : Matrix (Fin w) (Fin w) ℂ)
    (P Q R L : Matrix (Fin w) (Fin r) ℂ) (EQ EL : Matrix (Fin r) (Fin r) ℂ) (z : ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  L.conjTranspose * C * P * EQ⁻¹ - EL⁻¹ * R.conjTranspose * Q - z • (L.conjTranspose * Q)

theorem fresh_middle_transfer_frame_product {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q : Matrix (Fin w) (Fin r) ℂ) :
    freshMiddleTransfer B C Z z * Matrix.fromRows P Q =
      Matrix.fromRows Q (-(B⁻¹ * C * P) - B⁻¹ * (Z - z • 1) * Q) := by
  simp only [freshMiddleTransfer, Matrix.fromBlocks_mul_fromRows, Matrix.zero_mul,
    Matrix.one_mul, zero_add, Matrix.neg_mul, ← Matrix.mul_assoc]
  rfl

theorem fresh_middle_transfer_compression {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ) :
    (Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B C Z z * Matrix.fromRows P Q =
      R.conjTranspose * Q - S.conjTranspose * B⁻¹ * C * P -
        S.conjTranspose * B⁻¹ * (Z - z • 1) * Q := by
  rw [Matrix.mul_assoc, fresh_middle_transfer_frame_product,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  abel

theorem fresh_middle_polar_overlap_D21 {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S Q₀ L : Matrix (Fin w) (Fin r) ℂ)
    (EQ EL : Matrix (Fin r) (Fin r) ℂ)
    (hEQ : IsUnit EQ) (hEL : IsUnit EL) (hELStar : EL.conjTranspose = EL)
    (hQ : Q = Q₀ * EQ) (hS : B⁻¹.conjTranspose * S = L * EL) :
    (Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B C Z z * Matrix.fromRows P Q =
      -(EL * (L.conjTranspose * Z * Q₀ + freshMiddlePolarShift C P Q₀ R L EQ EL z) * EQ) := by
  have hLeft : S.conjTranspose * B⁻¹ = EL * L.conjTranspose := by
    have h := congrArg Matrix.conjTranspose hS
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hELStar] using h
  have hEQCancel : EQ⁻¹ * EQ = 1 := Matrix.nonsing_inv_mul EQ ((Matrix.isUnit_iff_isUnit_det _).mp hEQ)
  have hELCancel : EL * EL⁻¹ = 1 := Matrix.mul_nonsing_inv EL ((Matrix.isUnit_iff_isUnit_det _).mp hEL)
  have hELCancel' (A : Matrix (Fin r) (Fin r) ℂ) : EL * (EL⁻¹ * A) = A := by
    rw [← Matrix.mul_assoc, hELCancel, Matrix.one_mul]
  rw [fresh_middle_transfer_compression, hLeft, hQ]
  unfold freshMiddlePolarShift
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc,
    hEQCancel, hELCancel']
  abel

theorem fresh_middle_polar_adjoint_factor {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (R S L : Matrix (Fin w) (Fin r) ℂ) (EL : Matrix (Fin r) (Fin r) ℂ)
    (hEL : IsUnit EL) (hS : B⁻¹.conjTranspose * S = L * EL) :
    (freshMiddleTransfer B C Z z).conjTranspose * Matrix.fromRows R S =
      Matrix.fromRows (-(C.conjTranspose * L))
        (R * EL⁻¹ - (Z - z • 1).conjTranspose * L) * EL := by
  have hCancel : EL⁻¹ * EL = 1 := Matrix.nonsing_inv_mul EL ((Matrix.isUnit_iff_isUnit_det _).mp hEL)
  simp only [freshMiddleTransfer, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_mul_fromRows,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_one, Matrix.conjTranspose_neg,
    Matrix.conjTranspose_mul, Matrix.zero_mul, Matrix.one_mul, zero_add, Matrix.neg_mul,
    Matrix.fromRows_mul]
  congr 1
  · rw [Matrix.mul_assoc, hS]
    simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, hS]
    simp only [Matrix.sub_mul, Matrix.mul_assoc, hCancel, Matrix.mul_one]
    noncomm_ring

end PeriodicBands
