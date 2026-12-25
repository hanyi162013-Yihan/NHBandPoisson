module

public import NHBandPoisson.CrossoverRankOneLocalDeterminant
public import NHBandPoisson.CrossoverScalarAngularAction

/-! The six local scalar coefficients in (16.3), with bounds
valid even when a positive increment leaves the regular chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "M" => Matrix (Fin 1) (Fin 1) ℂ
local notation "sM" => crossoverRankOneScalarMatrix

private theorem sM_mul (x y : ℂ) : sM x*sM y=sM (x*y) := by
  simp [crossoverRankOneScalarMatrix,smul_smul,mul_comm]

private theorem sM_sub (x y : ℂ) : sM x-sM y=sM (x-y) :=
  crossoverRankOneScalarMatrix_sub _ _

private theorem sM_real_adjoint (x : ℝ) : (sM (x:ℂ))ᴴ=sM (x:ℂ) := by
  simp [crossoverRankOneScalarMatrix,Matrix.conjTranspose_smul]

private theorem sM_adjoint (x : ℂ) : (sM x)ᴴ=sM (star x) := by
  simp [crossoverRankOneScalarMatrix,Matrix.conjTranspose_smul]

private theorem sM_inv (x : ℂ) : (sM x)⁻¹=sM x⁻¹ :=
  ginibreMatrix_inv_smul_one_finOne x

private theorem sM_apply_zero (x : ℂ) : sM x 0 0=x := by
  simp [crossoverRankOneScalarMatrix,smul_eq_mul]

private theorem sM_smul (x y : ℂ) : x • sM y=sM (x*y) := by
  simp only [crossoverRankOneScalarMatrix,smul_smul]

private theorem sM_one : sM 1=1 := one_smul _ _

theorem crossoverRankOneLocalCoefficients_eq (g h : ℝ) :
    let S := (g:ℂ)^2+1+(h:ℂ)^2
    (ginibreSpecialActualBlocks (sM (g:ℂ)) (sM (h:ℂ))).map (fun A ↦ A 0 0) =
      ⟨(g:ℂ)/S,-(h:ℂ)^2/S,
        (1+(h:ℂ)^2)/(3*S),(g:ℂ)*(h:ℂ)^2/(3*S),
        (g:ℂ)*(h:ℂ)^2/(3*S),(h:ℂ)^2*(1+(g:ℂ)^2)/(3*S)⟩ := by
  intro S
  have hS : S≠0 := by
    have hr : 0 < g^2+1+h^2 := by positivity
    have hR : S=((g^2+1+h^2:ℝ):ℂ) := by simp [S]
    rw [hR,ne_eq,Complex.ofReal_eq_zero]
    exact hr.ne'
  have hW : ginibreLocalSpecialWeight (sM (g:ℂ)) (sM (h:ℂ)) = sM (S/3) := by
    unfold ginibreLocalSpecialWeight ginibreTripleWeight
    have hAdd (x y : ℂ) : sM x+sM y=sM (x+y) := by
      simp only [crossoverRankOneScalarMatrix,add_smul]
    rw [sM_real_adjoint,sM_real_adjoint,sM_mul,sM_mul,← sM_one,hAdd,hAdd,sM_smul]
    congr 1
    unfold S
    ring
  simp only [ginibreSpecialActualBlocks,GinibreSpecialLinearBlocks.map,
    ginibreLocalSpecialThetaLeft,ginibreLocalSpecialThetaRight,
    ginibreLocalSpecialEdgeCovariance_eq_blocks,Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₁₂,Matrix.toBlocks_fromBlocks₂₁,Matrix.toBlocks_fromBlocks₂₂,
    hW,sM_inv,sM_mul,sM_adjoint,sM_smul,sM_sub,sM_apply_zero,map_mul,
    Complex.star_def,Complex.conj_ofReal,← sM_one]
  congr 1 <;> field_simp [hS] <;> ring

theorem crossoverRankOneLocalCoefficients_norm_le (g h : ℝ) :
    let B := (ginibreSpecialActualBlocks (sM (g:ℂ)) (sM (h:ℂ))).map (fun A ↦ A 0 0)
    ‖B.leftMean‖ ≤ 1+h^2 ∧ ‖B.rightMean‖ ≤ 1+h^2 ∧
      ‖B.topLeft‖ ≤ 1+h^2 ∧ ‖B.topRight‖ ≤ 1+h^2 ∧
      ‖B.bottomLeft‖ ≤ 1+h^2 ∧ ‖B.bottomRight‖ ≤ 1+h^2 := by
  intro B
  let S := g^2+1+h^2
  have hS : 0 < S := by unfold S; positivity
  have hg : |g| ≤ S := by
    have hgg : g^2=|g|^2 := (sq_abs g).symm
    unfold S
    nlinarith only [sq_nonneg (|g|-1),abs_nonneg g,sq_nonneg h,hgg]
  have hh : h^2 ≤ S := by unfold S; nlinarith only [sq_nonneg g]
  have hS' : 0 < 3*S := by positivity
  have hExp : 0 ≤ 1+h^2 := by positivity
  have h₁ : |g|/S ≤ 1+h^2 := (div_le_one hS).mpr hg |>.trans (by linarith only [sq_nonneg h])
  have h₂ : h^2/S ≤ 1+h^2 := (div_le_one hS).mpr hh |>.trans (by linarith only [sq_nonneg h])
  have h₃ : (1+h^2)/(3*S) ≤ 1+h^2 := by
    apply (div_le_iff₀ hS').mpr
    have hThree : 1 ≤ 3*S := by unfold S; nlinarith only [sq_nonneg g,sq_nonneg h]
    exact le_mul_of_one_le_right hExp hThree
  have h₄ : |g| * h^2/(3*S) ≤ 1+h^2 := by
    apply (div_le_iff₀ hS').mpr
    have hUpper := mul_le_mul_of_nonneg_right hg (sq_nonneg h)
    nlinarith only [hUpper,hS.le,mul_nonneg hS.le (sq_nonneg h)]
  have h₆ : h^2*(1+g^2)/(3*S) ≤ 1+h^2 := by
    apply (div_le_iff₀ hS').mpr
    have hUpper : 1+g^2 ≤ S := by unfold S; linarith only [sq_nonneg h]
    nlinarith only [mul_le_mul_of_nonneg_left hUpper (sq_nonneg h),mul_nonneg hS.le (sq_nonneg h)]
  unfold B
  rw [crossoverRankOneLocalCoefficients_eq]
  have hSabs : |g^2+1+h^2| = S := abs_of_nonneg hS.le
  simp only [← Complex.ofReal_one,← Complex.ofReal_pow,← Complex.ofReal_add,← Complex.ofReal_neg,
    ← Complex.ofReal_ofNat,← Complex.ofReal_mul,← Complex.ofReal_div,Complex.norm_real,Real.norm_eq_abs,
    abs_div,abs_neg,abs_mul,hSabs,abs_of_nonneg (by norm_num : (0:ℝ)≤3),abs_of_nonneg (sq_nonneg h),
    abs_of_nonneg (by positivity : 0 ≤ 1+g^2),abs_of_nonneg hExp]
  exact ⟨h₁,h₂,h₃,h₄,h₄,h₆⟩

end NHBandPoisson
