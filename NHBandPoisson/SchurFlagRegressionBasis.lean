module

public import NHBandPoisson.SchurFlagGaussianRows

/-! A change of constraint basis preserves Gaussian regression and
transforms its density by the inverse real determinant. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix BigOperators NNReal ENNReal ComplexConjugate

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

omit [DecidableEq I] in
theorem gram_left_mul (L : Matrix I I ℂ) (C : Matrix I J ℂ) :
    (L*C) * (L*C)ᴴ = L * (C*Cᴴ) * Lᴴ := by
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem gaussianConstraintLift_left_mul (L : Matrix I I ℂ) (C : Matrix I J ℂ)
    (hL : L.det ≠ 0) (s : I → ℂ) :
    gaussianConstraintLift (L*C) (L *ᵥ s) = gaussianConstraintLift C s := by
  let G := C*Cᴴ
  have hU : IsUnit L.det := isUnit_iff_ne_zero.mpr hL
  have hH : IsUnit Lᴴ.det := by
    rw [Matrix.det_conjTranspose]
    exact hU.star
  unfold gaussianConstraintLift
  rw [gram_left_mul,Matrix.conjTranspose_mul,Matrix.mul_inv_rev,Matrix.mul_inv_rev]
  simp only [Matrix.mulVec_mulVec]
  congr 1
  calc
    _ = Cᴴ * (Lᴴ * (Lᴴ⁻¹ * ((G⁻¹ * L⁻¹) * L))) := by simp only [G,Matrix.mul_assoc]
    _ = _ := by rw [Matrix.mul_nonsing_inv_cancel_left Lᴴ _ hH,
      Matrix.nonsing_inv_mul_cancel_right L G⁻¹ hU]

theorem gaussianConstraintRegression_left_mul (L : Matrix I I ℂ) (C : Matrix I J ℂ)
    (hL : L.det ≠ 0) (s : I → ℂ) (x : J → ℂ) :
    x - gaussianConstraintLift (L*C) ((L*C) *ᵥ x) + gaussianConstraintLift (L*C) (L *ᵥ s) =
      x - gaussianConstraintLift C (C *ᵥ x) + gaussianConstraintLift C s := by
  rw [← Matrix.mulVec_mulVec,gaussianConstraintLift_left_mul L C hL,
    gaussianConstraintLift_left_mul L C hL]

theorem det_gram_left_mul_re (L : Matrix I I ℂ) (C : Matrix I J ℂ) :
    ((L*C) * (L*C)ᴴ).det.re = ‖L.det‖ ^ 2 * (C*Cᴴ).det.re := by
  rw [gram_left_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose]
  change (L.det * (C*Cᴴ).det * conj L.det).re = _
  rw [mul_right_comm,Complex.mul_conj',← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem gaussianConstraintRowDensity_left_mul {σ : ℝ≥0}
    (L : Matrix I I ℂ) (C : Matrix I J ℂ) (hL : L.det ≠ 0) (hC : (C*Cᴴ).det ≠ 0)
    (s : I → ℂ) :
    gaussianConstraintRowDensity σ (L*C) (L *ᵥ s) =
      (ENNReal.ofReal (‖L.det‖ ^ 2))⁻¹ * gaussianConstraintRowDensity σ C s := by
  have hG : ((L*C)*(L*C)ᴴ).det ≠ 0 := by
    rw [gram_left_mul,Matrix.det_mul,Matrix.det_mul,Matrix.det_conjTranspose]
    exact mul_ne_zero (mul_ne_zero hL hC) ((map_ne_zero (starRingEnd ℂ)).mpr hL)
  have hE := congrArg directionLengthSq (gaussianConstraintLift_left_mul L C hL s)
  rw [directionLengthSq_gaussianConstraintLift _ hG,directionLengthSq_gaussianConstraintLift _ hC] at hE
  unfold gaussianConstraintRowDensity
  rw [hE,det_gram_left_mul_re,mul_comm (‖L.det‖ ^ 2),div_mul_eq_div_div,ENNReal.ofReal_div_of_pos
    (sq_pos_of_pos (norm_pos_iff.mpr hL)),div_eq_mul_inv,mul_comm]

end NHBandPoisson
