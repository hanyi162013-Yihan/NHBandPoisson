module

public import NHBandPoisson.CrossoverSchurPinSymmetricEntire
public import NHBandPoisson.CrossoverSchurPinCenteredFloor

/-! Spectral flooring controls a general marked base. Symmetrizing
the perturbation keeps a quadratic error even when the marked
diagonal blocks are nonzero. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "N" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ

def crossoverSchurPinDiagonalEnergy (C : N) :=
  ginibreComplexFrobeniusSq C.toBlocks₁₁ + ginibreComplexFrobeniusSq C.toBlocks₂₂

theorem normSq_det_add_diagonal_pin_le (C : N) (D E : M) {η d : ℝ} (hη : 0<η)
    (hd : 2*η⁻¹^2*(ginibreComplexFrobeniusSq D+ginibreComplexFrobeniusSq E) ≤ d) (v : ℂ) :
    let H := Matrix.fromBlocks D 0 0 E
    let b := 2*η⁻¹^2*crossoverSchurPinDiagonalEnergy C
    ‖(C+v • H).det‖^2 ≤ (crossoverSchurPinBlockProduct C η*Real.exp b)*Real.exp (d*‖v‖^2) := by
  intro H b
  let V := C.toBlocks₁₁
  let Z := C.toBlocks₂₂
  have hsm (T : M) : ginibreComplexFrobeniusSq (v • T) = ‖v‖^2*ginibreComplexFrobeniusSq T := by
    simp only [ginibreComplexFrobeniusSq,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
  have hh : η⁻¹^2*(ginibreComplexFrobeniusSq (V+v • D)+ginibreComplexFrobeniusSq (Z+v • E)) ≤ b+d*‖v‖^2 := by
    have h₁ := ginibreComplexFrobeniusSq_add_le V (v • D)
    have h₂ := ginibreComplexFrobeniusSq_add_le Z (v • E)
    rw [hsm] at h₁ h₂
    have h := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg η⁻¹)
    have h' := mul_le_mul_of_nonneg_right hd (sq_nonneg ‖v‖)
    dsimp only [b,crossoverSchurPinDiagonalEnergy]
    change _ ≤ 2*η⁻¹^2*(ginibreComplexFrobeniusSq V+ginibreComplexFrobeniusSq Z)+_
    nlinarith only [h,h']
  have he : C+v • H=Matrix.fromBlocks (V+v • D) C.toBlocks₁₂ C.toBlocks₂₁ (Z+v • E) := by
    conv_lhs => lhs; rw [← Matrix.fromBlocks_toBlocks C]
    simp only [H,Matrix.fromBlocks_smul,Matrix.fromBlocks_add,smul_zero,add_zero,V,Z]
  rw [he,mul_assoc,← Real.exp_add]
  exact (normSq_and_error_crossoverSchurPinBlockFloor _ _ _ _ hη hh).1

theorem differentiable_det_add_smul_crossoverSchurPin (C H : N) :
    Differentiable ℂ (fun z : ℂ ↦ (C+z • H).det) := by
  simp only [Matrix.det_apply',Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact Differentiable.fun_sum fun p _ ↦ (Differentiable.fun_finsetProd fun j _ ↦
    (differentiable_const _).add (differentiable_id.mul_const _)).const_mul _

theorem abs_symmetric_normSq_det_add_diagonal_pin_sub_le (C : N) (D E : M) {η d : ℝ} (hη : 0<η)
    (hd : 2*η⁻¹^2*(ginibreComplexFrobeniusSq D+ginibreComplexFrobeniusSq E) ≤ d) :
    let H := Matrix.fromBlocks D 0 0 E
    let b := 2*η⁻¹^2*crossoverSchurPinDiagonalEnergy C
    |(‖(C+H).det‖^2+‖(C-H).det‖^2)/2-‖C.det‖^2| ≤ (crossoverSchurPinBlockProduct C η*Real.exp b)*
      (2*(Real.exp (1/2)+1)*d*Real.exp d) := by
  intro H b
  let f (z : ℂ) := (C+z • H).det
  have hf := differentiable_det_add_smul_crossoverSchurPin C H
  have hD : 0≤d := (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (add_nonneg (ginibreComplexFrobeniusSq_nonneg _) (ginibreComplexFrobeniusSq_nonneg _))).trans hd
  have hh := abs_symmetric_normSq_sub_le_of_entire_gaussian_growth f hf
    (mul_pos (crossoverSchurPinBlockProduct_pos C hη) (Real.exp_pos b)) hD (normSq_det_add_diagonal_pin_le C D E hη hd)
  simpa only [f,one_smul,neg_smul,zero_smul,add_zero,sub_eq_add_neg] using hh

theorem norm_symmetric_det_add_diagonal_pin_sub_le (C : N) (D E : M) {η d : ℝ} (hη : 0<η)
    (hd : 2*η⁻¹^2*(ginibreComplexFrobeniusSq D+ginibreComplexFrobeniusSq E) ≤ d) :
    let H := Matrix.fromBlocks D 0 0 E
    let b := 2*η⁻¹^2*crossoverSchurPinDiagonalEnergy C
    ‖((C+H).det+(C-H).det)/2-C.det‖ ≤ Real.sqrt (crossoverSchurPinBlockProduct C η*Real.exp b)*
      ((Real.exp (1/2)+1)*d*Real.exp d) := by
  intro H b
  let f (z : ℂ) := (C+z • H).det
  have hf := differentiable_det_add_smul_crossoverSchurPin C H
  have hD : 0≤d := (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
    (add_nonneg (ginibreComplexFrobeniusSq_nonneg _) (ginibreComplexFrobeniusSq_nonneg _))).trans hd
  have hh := norm_symmetric_sub_le_of_entire_gaussian_growth f hf
    (mul_pos (crossoverSchurPinBlockProduct_pos C hη) (Real.exp_pos b)) hD (normSq_det_add_diagonal_pin_le C D E hη hd)
  simpa only [f,one_smul,neg_smul,zero_smul,add_zero,sub_eq_add_neg] using hh

end NHBandPoisson
