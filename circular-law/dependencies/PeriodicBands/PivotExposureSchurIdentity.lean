module

public import PeriodicBands.PivotGraphVolumeBalance
public import PeriodicBands.SchurInverseFormula

/-! # Exact determinant factorization after exposing the pivot rows and columns -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def pivotShearedExposure {r s : ℕ} (X : Matrix (Fin r) (Fin s) ℂ)
    (Y : Matrix (Fin s) (Fin r) ℂ)
    (H : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ) :
    Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ :=
  lowerBlockShear (-Y) * H * upperBlockShear (-X)

theorem pivot_shears_fix_fresh_square {r s : ℕ} (X : Matrix (Fin r) (Fin s) ℂ)
    (Y : Matrix (Fin s) (Fin r) ℂ) (Z : Matrix (Fin s) (Fin s) ℂ) :
    lowerBlockShear (-Y) * Matrix.fromBlocks 0 0 0 Z * upperBlockShear (-X) =
      Matrix.fromBlocks 0 0 0 Z := by
  simp only [lowerBlockShear, upperBlockShear, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add]

theorem pivot_sheared_exposure_top_left {r s : ℕ} (X : Matrix (Fin r) (Fin s) ℂ)
    (Y : Matrix (Fin s) (Fin r) ℂ)
    (H : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ) :
    (pivotShearedExposure X Y H).submatrix Sum.inl Sum.inl = H.submatrix Sum.inl Sum.inl := by
  rw [← Matrix.fromBlocks_toBlocks H]
  simp only [pivotShearedExposure, lowerBlockShear, upperBlockShear, Matrix.fromBlocks_multiply,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, Matrix.mul_one, add_zero, zero_add,
    Matrix.toBlocks_fromBlocks₁₁]
  ext i j
  rfl

theorem pivot_exposure_shear_identity {r s : ℕ} (K : Matrix (Fin r) (Fin r) ℂ)
    (E Z : Matrix (Fin s) (Fin s) ℂ) (X : Matrix (Fin r) (Fin s) ℂ)
    (Y : Matrix (Fin s) (Fin r) ℂ)
    (H : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ) :
    lowerBlockShear (-Y) *
      (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X + H +
        Matrix.fromBlocks 0 0 0 Z) * upperBlockShear (-X) =
      Matrix.fromBlocks
        (K + (pivotShearedExposure X Y H).submatrix Sum.inl Sum.inl)
        ((pivotShearedExposure X Y H).submatrix Sum.inl Sum.inr)
        ((pivotShearedExposure X Y H).submatrix Sum.inr Sum.inl)
        (E + (pivotShearedExposure X Y H).submatrix Sum.inr Sum.inr + Z) := by
  have hL : lowerBlockShear (-Y) * lowerBlockShear Y = 1 := by
    simp only [lowerBlockShear, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_add_cancel, Matrix.fromBlocks_one]
  have hU : upperBlockShear X * upperBlockShear (-X) = 1 := by
    simp only [upperBlockShear, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, add_neg_cancel, neg_add_cancel, Matrix.fromBlocks_one]
  have hBase : lowerBlockShear (-Y) *
      (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X) * upperBlockShear (-X) =
      Matrix.fromBlocks K 0 0 E := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.one_mul,
      Matrix.mul_assoc, hU, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hBase,
    pivot_shears_fix_fresh_square]
  change Matrix.fromBlocks K 0 0 E + pivotShearedExposure X Y H + Matrix.fromBlocks 0 0 0 Z = _
  rw [← Matrix.fromBlocks_toBlocks (pivotShearedExposure X Y H), Matrix.fromBlocks_add, Matrix.fromBlocks_add]
  simp only [zero_add, add_zero]
  rfl

theorem pivot_exposure_determinant_identity {r s : ℕ} (K : Matrix (Fin r) (Fin r) ℂ)
    (E Z : Matrix (Fin s) (Fin s) ℂ) (X : Matrix (Fin r) (Fin s) ℂ)
    (Y : Matrix (Fin s) (Fin r) ℂ)
    (H : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℂ)
    (hK : IsUnit (K + H.submatrix Sum.inl Sum.inl)) :
    (lowerBlockShear Y * Matrix.fromBlocks K 0 0 E * upperBlockShear X + H +
        Matrix.fromBlocks 0 0 0 Z).det =
      (K + H.submatrix Sum.inl Sum.inl).det *
        (Z + (E + ((pivotShearedExposure X Y H).submatrix Sum.inr Sum.inr -
          (pivotShearedExposure X Y H).submatrix Sum.inr Sum.inl *
            (K + H.submatrix Sum.inl Sum.inl)⁻¹ *
            (pivotShearedExposure X Y H).submatrix Sum.inl Sum.inr))).det := by
  have hDet := congrArg Matrix.det (pivot_exposure_shear_identity K E Z X Y H)
  have hL : (lowerBlockShear (-Y)).det = 1 := by
    rw [lowerBlockShear, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, one_mul]
  have hU : (upperBlockShear (-X)).det = 1 := by
    rw [upperBlockShear, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, one_mul]
  rw [Matrix.det_mul, Matrix.det_mul, hL, hU, one_mul, mul_one,
    pivot_sheared_exposure_top_left] at hDet
  rw [hDet]
  letI := hK.invertible
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  congr 1
  congr 1
  abel

end PeriodicBands
