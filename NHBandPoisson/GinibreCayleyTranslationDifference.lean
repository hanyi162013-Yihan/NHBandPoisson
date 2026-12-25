module

public import NHBandPoisson.GinibreCayleyTranslation

/-! An exact finite-difference formula for Cayley chart changes. -/

@[expose] public noncomputable section

open Matrix

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "M" => Matrix F F ℂ
local notation "U" => ComplexUnitary F

theorem ginibreCayleyTranslationQ_affine (V : U) (H : M) :
    ginibreCayleyTranslationQ V H=(V.val+1)+Complex.I • ((V.val-1)*H) := by
  simp only [ginibreCayleyTranslationQ,ginibreCayleyDenominator,ginibreCayleyNumerator,
    Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,smul_sub]
  abel

theorem ginibreCayleyTranslationP_affine (V : U) (H : M) :
    ginibreCayleyTranslationP V H=(V.val-1)+Complex.I • ((V.val+1)*H) := by
  simp only [ginibreCayleyTranslationP,ginibreCayleyDenominator,ginibreCayleyNumerator,
    Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.one_mul,smul_add]
  abel

theorem ginibreCayleyTranslation_difference (V : U) (H K : M) (hH : H.IsHermitian)
    (h₀ : IsUnit (ginibreCayleyTranslationQ V H).det) (h₁ : IsUnit (ginibreCayleyTranslationQ V K).det) :
    ginibreCayleyTranslation V K-ginibreCayleyTranslation V H =
      (4:ℂ) • (((ginibreCayleyTranslationQ V H)⁻¹)ᴴ*(K-H)*(ginibreCayleyTranslationQ V K)⁻¹) := by
  let Q₀ := ginibreCayleyTranslationQ V H
  let Q₁ := ginibreCayleyTranslationQ V K
  let P₀ := ginibreCayleyTranslationP V H
  let P₁ := ginibreCayleyTranslationP V K
  have hQ : Q₁-Q₀=Complex.I • ((V.val-1)*(K-H)) := by
    dsimp only [Q₁,Q₀]
    rw [ginibreCayleyTranslationQ_affine V K,ginibreCayleyTranslationQ_affine V H,
      Matrix.mul_sub,smul_sub]
    abel
  have hP : P₁-P₀=Complex.I • ((V.val+1)*(K-H)) := by
    dsimp only [P₁,P₀]
    rw [ginibreCayleyTranslationP_affine V K,ginibreCayleyTranslationP_affine V H,
      Matrix.mul_sub,smul_sub]
    abel
  have hBase : P₀*Q₀⁻¹*Q₀=P₀ := by rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul Q₀ h₀,Matrix.mul_one]
  have hR : P₁*Q₁⁻¹-P₀*Q₀⁻¹ = ((P₁-P₀)-(P₀*Q₀⁻¹)*(Q₁-Q₀))*Q₁⁻¹ := by
    have hAlt : (P₁-P₀)-(P₀*Q₀⁻¹)*(Q₁-Q₀)=P₁-(P₀*Q₀⁻¹)*Q₁ := by
      rw [Matrix.mul_sub,hBase]
      abel
    rw [hAlt,Matrix.sub_mul,Matrix.mul_assoc (P₀*Q₀⁻¹),Matrix.mul_nonsing_inv Q₁ h₁,Matrix.mul_one]
  change ((-Complex.I) • (P₁*Q₁⁻¹))-((-Complex.I) • (P₀*Q₀⁻¹)) = _
  rw [← smul_sub,hR,hP,hQ,Matrix.mul_smul,← smul_sub,← Matrix.mul_assoc (P₀*Q₀⁻¹),
    ← Matrix.sub_mul,ginibreCayleyTranslation_adjoint_solve V H hH h₀,
    Matrix.smul_mul,smul_smul,Matrix.smul_mul]
  rw [neg_mul,Complex.I_mul_I,neg_neg,one_smul,Matrix.smul_mul]

theorem ginibreCayleyTranslationQ_eq_add_cayley_mul_denominator (V : U) (H : M) (hH : H.IsHermitian) :
    ginibreCayleyTranslationQ V H =
      (1+V.val*(ginibreCayley H hH).val)*ginibreCayleyDenominator H := by
  rw [Matrix.add_mul,Matrix.one_mul,Matrix.mul_assoc,ginibreCayley_mul_denominator]
  unfold ginibreCayleyTranslationQ
  abel

theorem ginibreCayleyTranslation_numerator (V : U) (H : M)
    (hQ : IsUnit (ginibreCayleyTranslationQ V H).det) :
    ginibreCayleyNumerator (ginibreCayleyTranslation V H) =
      (2:ℂ) • ((V.val*ginibreCayleyNumerator H)*(ginibreCayleyTranslationQ V H)⁻¹) := by
  let P := ginibreCayleyTranslationP V H
  let Q := ginibreCayleyTranslationQ V H
  let D := ginibreCayleyDenominator H
  have hI : Complex.I*(-Complex.I)=1 := by rw [mul_neg,Complex.I_mul_I,neg_neg]
  change 1+Complex.I • ((-Complex.I) • (P*Q⁻¹)) = _
  rw [smul_smul,hI,one_smul,← Matrix.mul_nonsing_inv Q hQ,← Matrix.add_mul]
  have h : Q+P=(2:ℂ) • (V.val*ginibreCayleyNumerator H) := by
    change (V.val*ginibreCayleyNumerator H+D)+(V.val*ginibreCayleyNumerator H-D)=_
    module
  rw [h,Matrix.smul_mul]

theorem ginibreCayley_ginibreCayleyTranslation (V : U) (H : M) (hH : H.IsHermitian)
    (hQ : IsUnit (ginibreCayleyTranslationQ V H).det) :
    ginibreCayley (ginibreCayleyTranslation V H) (ginibreCayleyTranslation_isHermitian V H hH hQ) =
      V*ginibreCayley H hH := by
  let F₀ := ginibreCayleyTranslation V H
  let hF₀ := ginibreCayleyTranslation_isHermitian V H hH hQ
  let D₀ := ginibreCayleyDenominator F₀
  have hD₀ : IsUnit D₀.det := isUnit_det_ginibreCayleyDenominator F₀ hF₀
  have h : (V.val*(ginibreCayley H hH).val)*D₀=ginibreCayleyNumerator F₀ := by
    dsimp only [D₀,F₀]
    rw [ginibreCayleyTranslation_denominator V H hQ,Matrix.mul_smul,← Matrix.mul_assoc,
      Matrix.mul_assoc V.val,ginibreCayley_mul_denominator,ginibreCayleyTranslation_numerator V H hQ]
  apply Subtype.ext
  change (ginibreCayley F₀ hF₀).val = V.val*(ginibreCayley H hH).val
  calc
    _ = ((ginibreCayley F₀ hF₀).val*D₀)*D₀⁻¹ := by
      rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv D₀ hD₀,Matrix.mul_one]
    _ = ((V.val*(ginibreCayley H hH).val)*D₀)*D₀⁻¹ := by rw [ginibreCayley_mul_denominator,← h]
    _ = _ := by rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv D₀ hD₀,Matrix.mul_one]

end NHBandPoisson
