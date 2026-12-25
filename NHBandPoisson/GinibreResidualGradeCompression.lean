module

public import NHBandPoisson.GinibreResidualGrade
public import NHBandPoisson.GinibreResidualBlockNorms
public import NHBandPoisson.GinibreScalarAugmentedGauge
public import NHBandPoisson.GinibreGradeCircleRemainder

/-! The residual interpolation of the original determinant is an affine
polynomial, with an exact compression of the augmented operator on the
site and edge complement. -/

@[expose] public noncomputable section

open Matrix
open scoped Polynomial

namespace NHBandPoisson

variable {V I J : Type*} [Fintype V] [DecidableEq V]
  [Fintype I] [DecidableEq I] [Fintype J]
local notation "M" => Matrix V V ℂ

theorem ginibreSpecialGradeSite_eq_affine
    (B Θ K D M₀ : M) (a ω : ℂ) (Q : Matrix V I ℂ) :
    ginibreSpecialGradeSite B Θ K D M₀ a ω Q =
      ginibreSpecialSiteCompressed B Θ K D a Q+
        ω • Matrix.fromBlocks 0 (Qᴴ*M₀*Q) (-(Qᴴ*M₀ᴴ*Q)) 0 := by
  unfold ginibreSpecialGradeSite ginibreSpecialSiteCompressed
  ext (i|i) (j|j) <;> simp [sub_eq_add_neg]

theorem eval_ginibreSpecialGradePolynomial
    (B Θ K D M₀ : M) (a ω : ℂ) (Q : Matrix V I ℂ) :
    (ginibreAffineDeterminantPolynomial (ginibreSpecialSiteCompressed B Θ K D a Q)
      (Matrix.fromBlocks 0 (Qᴴ*M₀*Q) (-(Qᴴ*M₀ᴴ*Q)) 0)).eval ω =
      (ginibreSpecialGradeSite B Θ K D M₀ a ω Q).det := by
  rw [eval_ginibreAffineDeterminantPolynomial,ginibreSpecialGradeSite_eq_affine]

theorem ginibreSpecialGradeEdge_eq_compression
    (B Θ K M₀ R : M) (a ω : ℂ) (Q Y : Matrix V I ℂ) :
    let P := Matrix.fromBlocks Q 0 0 Y
    ginibreSpecialGradeEdge B Θ K M₀ R a ω Q Y =
      Pᴴ*(ginibreScalarAugmentedOperator B Θ K a+ω • ginibreResidualOffDiagonal (M₀*R))*P := by
  intro P
  have h : ω • ginibreResidualOffDiagonal (M₀*R)=
      Matrix.fromBlocks 0 (ω • (M₀*R)) (-(ω • (M₀*R)ᴴ)) 0 := by
    ext (i|i) (j|j) <;> simp [ginibreResidualOffDiagonal]
  rw [ginibreSpecialGradeEdge,ginibreScalarAugmentedOperator,h,Matrix.fromBlocks_add]
  simp only [P,Matrix.fromBlocks_conjTranspose,Matrix.conjTranspose_zero,Matrix.fromBlocks_multiply,
    Matrix.mul_add,Matrix.add_mul,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_neg,Matrix.neg_mul,smul_zero,neg_zero,sub_eq_add_neg]

theorem det_ginibreSpecialGradeSite_eq_augmented
    (B Θ K D M₀ R : M) (a ω : ℂ) (Q Y : Matrix V I ℂ)
    (N : Matrix V J ℂ) (C : Matrix J V ℂ) (T : Matrix J J ℂ)
    (hRan : D*Q=Y*(Yᴴ*D*Q)) (hQ : Qᴴ*N=0) (hR : R*D=1+N*C) (hM : M₀*N=N*T) :
    let P := Matrix.fromBlocks Q 0 0 Y
    (ginibreSpecialGradeSite B Θ K D M₀ a ω Q).det =
      (‖(Yᴴ*D*Q).det‖^2:ℝ) •
        (Pᴴ*(ginibreScalarAugmentedOperator B Θ K a+ω • ginibreResidualOffDiagonal (M₀*R))*P).det := by
  intro P
  rw [det_ginibreSpecialGradeSite _ _ _ _ _ R _ _ _ _ hRan
    (ginibreCompressedResidual_apply_volterra D R M₀ Q N C T hQ hR hM),
    ginibreSpecialGradeEdge_eq_compression]

end NHBandPoisson
