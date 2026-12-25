module

public import NHBandPoisson.GinibreFlatAugmentedInverse
public import NHBandPoisson.GinibreComplexFrobenius

/-! The centered flat covariance inverse acts as 3/2 on a slowly
varying array, with error controlled by its cyclic first differences. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace NHBandPoisson

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

theorem one_sub_smul_ginibreFlatEdgeKernel :
    (1:M)-(3/2:ℝ) • ginibreFlatEdgeKernel n=
      (1/6:ℝ) • (((1:M)-ginibreForwardShiftComplex n)+((1:M)-(ginibreForwardShiftComplex n).transpose)) := by
  have h : ginibreCycleAveragingComplex n=
      (1/3:ℝ) • ((1:M)+ginibreForwardShiftComplex n+(ginibreForwardShiftComplex n).transpose) := by
    unfold ginibreCycleAveragingComplex
    rw [show (1/3:ℂ)=((1/3:ℝ):ℂ) by norm_num]
    rfl
  rw [ginibreFlatEdgeKernel,h]
  module

theorem ginibreFlatEdgeKernel_inv_sub_scalar :
    (ginibreFlatEdgeKernel n)⁻¹-(3/2:ℝ) • (1:M)=
      (1/6:ℝ) • ((ginibreFlatEdgeKernel n)⁻¹*
        (((1:M)-ginibreForwardShiftComplex n)+((1:M)-(ginibreForwardShiftComplex n).transpose))) := by
  have hPos : (ginibreFlatEdgeKernel n).PosDef := by
    simpa only [ginibreFlatEdgeSchur,zero_div,zero_smul,add_zero] using
      (posDef_ginibreFlatEdgeSchur n (q:=0) le_rfl zero_lt_one)
  have hK : IsUnit (ginibreFlatEdgeKernel n).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hPos.isUnit
  rw [← Matrix.mul_smul,← one_sub_smul_ginibreFlatEdgeKernel,Matrix.mul_sub,
    Matrix.mul_one,Matrix.mul_smul,Matrix.nonsing_inv_mul _ hK]

theorem ginibreComplexFrobeniusSq_ginibreFlatEdgeKernel_inv_response_sub_le (A : M) :
    let K := ginibreFlatEdgeKernel n
    let S := ginibreForwardShiftComplex n
    ginibreComplexFrobeniusSq (K⁻¹*A-(3/2:ℝ) • A)≤
      (‖K⁻¹‖^2/18)*(ginibreComplexFrobeniusSq ((1-S)*A)+ginibreComplexFrobeniusSq ((1-S.transpose)*A)) := by
  intro K S
  have hK : K⁻¹*A-(3/2:ℝ) • A=(K⁻¹-(3/2:ℝ) • (1:M))*A := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
  let F := (1-S)*A
  let G := (1-S.transpose)*A
  rw [hK,ginibreFlatEdgeKernel_inv_sub_scalar,Matrix.smul_mul,Matrix.mul_assoc,Matrix.add_mul]
  change ginibreComplexFrobeniusSq ((1/6:ℝ) • (K⁻¹*(F+G)))≤_
  have hSq (T : M) : ginibreComplexFrobeniusSq ((1/6:ℝ) • T)=
      (1/6:ℝ)^2*ginibreComplexFrobeniusSq T := by
    simp only [ginibreComplexFrobeniusSq,Matrix.smul_apply,Complex.real_smul,norm_mul,mul_pow,
      Complex.norm_real,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤1/6),Finset.mul_sum]
  rw [hSq]
  have h := (ginibreComplexFrobeniusSq_mul_le K⁻¹ (F+G)).trans
    (mul_le_mul_of_nonneg_left (ginibreComplexFrobeniusSq_add_le F G) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

end NHBandPoisson
