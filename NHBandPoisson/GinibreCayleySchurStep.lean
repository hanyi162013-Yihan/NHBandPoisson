module

public import NHBandPoisson.GinibreCayleyTranslation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! The last row and column of the Cayley determinant reduce to a
scalar Schur complement with a positive real quadratic part. -/

@[expose] public noncomputable section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace NHBandPoisson

variable {m : ℕ}
local notation "F" => Fin m
local notation "M" => Matrix F F ℂ
local notation "V" => Matrix F (Fin 1) ℂ
local notation "P" => Matrix (F ⊕ Fin 1) (F ⊕ Fin 1) ℂ

def ginibreCayleyBorderHermitian (H : M) (z : V) (t : ℝ) : P :=
  Matrix.fromBlocks H z zᴴ (Matrix.diagonal fun _ : Fin 1 ↦ (t:ℂ))

theorem det_ginibreCayleyBorder (H : M) (z : V) (t : ℝ) (hH : H.IsHermitian) :
    ((1:P)-Complex.I • ginibreCayleyBorderHermitian H z t).det =
      (ginibreCayleyDenominator H).det *
        (1-Complex.I*(t:ℂ)+(zᴴ*(ginibreCayleyDenominator H)⁻¹*z) 0 0) := by
  let D := ginibreCayleyDenominator H
  have hA : (1:P)-Complex.I • ginibreCayleyBorderHermitian H z t =
      Matrix.fromBlocks D ((-Complex.I) • z) ((-Complex.I) • zᴴ)
        (1-Complex.I • Matrix.diagonal fun _ : Fin 1 ↦ (t:ℂ)) := by
    unfold ginibreCayleyBorderHermitian D ginibreCayleyDenominator
    rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_smul]
    ext (i|i) (j|j) <;> simp [neg_smul,Matrix.sub_apply,Matrix.one_apply]
  have hD := isUnit_det_ginibreCayleyDenominator H hH
  let : Invertible D := invertibleOfLeftInverse D D⁻¹ (Matrix.nonsing_inv_mul _ hD)
  rw [hA,Matrix.det_fromBlocks₁₁,invOf_eq_left_inv (Matrix.nonsing_inv_mul _ hD)]
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have hI : (-Complex.I)*(-Complex.I)=-(1:ℂ) := by
    rw [neg_mul_neg,Complex.I_mul_I]
  rw [hI,neg_one_smul,sub_neg_eq_add,Matrix.det_fin_one]
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.smul_apply,smul_eq_mul,
    Matrix.diagonal_apply_eq]
  rfl

def ginibreCayleyGram (H : M) : M :=
  ginibreCayleyDenominator H*(ginibreCayleyDenominator H)ᴴ

theorem ginibreCayleyGram_posDef (H : M) (hH : H.IsHermitian) :
    (ginibreCayleyGram H).PosDef := by
  let D := ginibreCayleyDenominator H
  have hD := isUnit_det_ginibreCayleyDenominator H hH
  apply (Matrix.posSemidef_self_mul_conjTranspose D).posDef_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [Matrix.det_mul,Matrix.det_conjTranspose]
  exact hD.mul (hD.map (starRingEnd ℂ))

theorem det_ginibreCayleyGram (H : M) :
    (ginibreCayleyGram H).det = (‖(ginibreCayleyDenominator H).det‖^2:ℝ) := by
  rw [ginibreCayleyGram,Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,
    Complex.mul_conj,Complex.normSq_eq_norm_sq]

theorem ginibreCayleyGram_inv (H : M) (hH : H.IsHermitian) :
    (ginibreCayleyGram H)⁻¹ =
      (ginibreCayleyDenominator H)⁻¹ᴴ*(ginibreCayleyDenominator H)⁻¹ := by
  let D := ginibreCayleyDenominator H
  have hD := isUnit_det_ginibreCayleyDenominator H hH
  have h₂ : Dᴴ*D⁻¹ᴴ=1 := by rw [← Matrix.conjTranspose_mul,Matrix.nonsing_inv_mul _ hD,Matrix.conjTranspose_one]
  apply Matrix.inv_eq_right_inv
  change D*Dᴴ*(D⁻¹ᴴ*D⁻¹)=1
  rw [Matrix.mul_assoc D Dᴴ _,← Matrix.mul_assoc Dᴴ D⁻¹ᴴ D⁻¹,h₂,Matrix.one_mul,
    Matrix.mul_nonsing_inv _ hD]

theorem ginibreCayleyDenominator_inv_add_adjoint (H : M) (hH : H.IsHermitian) :
    (ginibreCayleyDenominator H)⁻¹+(ginibreCayleyDenominator H)⁻¹ᴴ =
      (2:ℂ) • (ginibreCayleyGram H)⁻¹ := by
  let D := ginibreCayleyDenominator H
  have hD := isUnit_det_ginibreCayleyDenominator H hH
  have h₁ : D⁻¹ᴴ*Dᴴ=1 := by rw [← Matrix.conjTranspose_mul,Matrix.mul_nonsing_inv _ hD,Matrix.conjTranspose_one]
  have hG : (ginibreCayleyGram H)⁻¹=D⁻¹ᴴ*D⁻¹ := ginibreCayleyGram_inv H hH
  have hSum : Dᴴ+D=(2:ℂ) • (1:M) := by
    unfold D
    rw [ginibreCayleyDenominator_conjTranspose H hH]
    unfold ginibreCayleyDenominator ginibreCayleyNumerator
    module
  change D⁻¹+D⁻¹ᴴ=_
  calc
    _ = D⁻¹ᴴ*(Dᴴ+D)*D⁻¹ := by
      rw [Matrix.mul_add,Matrix.add_mul,h₁,Matrix.one_mul,Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hD,Matrix.mul_one]
    _ = _ := by rw [hSum,hG,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]

theorem re_ginibreCayleyDenominator_inv_quadratic (H : M) (z : V)
    (hH : H.IsHermitian) :
    ((zᴴ*(ginibreCayleyDenominator H)⁻¹*z) 0 0).re =
      ((zᴴ*(ginibreCayleyGram H)⁻¹*z) 0 0).re := by
  let D := ginibreCayleyDenominator H
  let G := ginibreCayleyGram H
  have hAdj : zᴴ*D⁻¹ᴴ*z = (zᴴ*D⁻¹*z)ᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  have h := congrArg (fun A : M ↦ ((zᴴ*A*z) 0 0).re) (ginibreCayleyDenominator_inv_add_adjoint H hH)
  change ((zᴴ*(D⁻¹+D⁻¹ᴴ)*z) 0 0).re=((zᴴ*((2:ℂ) • G⁻¹)*z) 0 0).re at h
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.add_apply,
    Matrix.smul_apply,smul_eq_mul,hAdj,Matrix.conjTranspose_apply,Complex.add_re,Complex.star_def,
    Complex.conj_re,Complex.mul_re] at h
  norm_num at h
  change ((zᴴ*D⁻¹*z) 0 0).re=((zᴴ*G⁻¹*z) 0 0).re
  linarith only [h]

theorem norm_sq_det_ginibreCayleyBorder (H : M) (z : V) (t : ℝ) (hH : H.IsHermitian) :
    let u := ((zᴴ*(ginibreCayleyGram H)⁻¹*z) 0 0).re
    let v := ((zᴴ*(ginibreCayleyDenominator H)⁻¹*z) 0 0).im
    ‖((1:P)-Complex.I • ginibreCayleyBorderHermitian H z t).det‖^2 =
      ‖(ginibreCayleyDenominator H).det‖^2*((1+u)^2+(t-v)^2) := by
  intro u v
  rw [det_ginibreCayleyBorder H z t hH,norm_mul,mul_pow]
  congr 1
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [Complex.add_re,Complex.sub_re,Complex.one_re,Complex.mul_re,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_self,sub_zero,
    Complex.add_im,Complex.sub_im,Complex.one_im,Complex.mul_im,one_mul,zero_add,zero_sub,
    re_ginibreCayleyDenominator_inv_quadratic H z hH]
  unfold u v
  ring

end NHBandPoisson
