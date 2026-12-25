module

public import NHBandPoisson.CrossoverBalancedCutBorder

/-! Removing the diagonal left by the lower cut reversal has an
ordinary determinant error controlled by the Hilbert–Schmidt size. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators

namespace NHBandPoisson

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq I] [DecidableEq N]
local notation "M" => Matrix I I ℂ
local notation "P" => Matrix I N ℂ
local notation "Q" => Matrix N I ℂ
local notation "S" => Matrix (I⊕N) (I⊕N) ℂ

theorem det_crossoverBorder_scales (A : M) (D : P) (E : Q) (q : ℂ) (hq : q≠0) :
    (Matrix.fromBlocks A (q • D) (q⁻¹ • E) (0:Matrix N N ℂ)).det=
      (Matrix.fromBlocks A D E (0:Matrix N N ℂ)).det := by
  let L : S := Matrix.fromBlocks 1 0 0 (q⁻¹ • (1:Matrix N N ℂ))
  let R : S := Matrix.fromBlocks 1 0 0 (q • (1:Matrix N N ℂ))
  let T : S := Matrix.fromBlocks A D E 0
  have hT : Matrix.fromBlocks A (q • D) (q⁻¹ • E) (0:Matrix N N ℂ)=L*T*R := by
    simp only [L,R,T,Matrix.fromBlocks_multiply,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_zero,
      Matrix.zero_mul,add_zero,zero_add,Matrix.one_mul,Matrix.mul_one,smul_zero]
  have hLR : L*R=1 := by
    simp only [L,R,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_zero,smul_smul,mul_inv_cancel₀ hq,one_smul,
      Matrix.fromBlocks_one]
  have hPhase : L.det*R.det=1 := by rw [← Matrix.det_mul,hLR,Matrix.det_one]
  rw [hT,Matrix.det_mul,Matrix.det_mul,mul_right_comm,hPhase,one_mul]

omit [DecidableEq I] [DecidableEq N] in
private theorem ginibreComplexFrobeniusSq_extend_zero (T : M) :
    ginibreComplexFrobeniusSq
      (Matrix.fromBlocks T (0:P) (0:Q) (0:Matrix N N ℂ))=ginibreComplexFrobeniusSq T := by
  simp only [ginibreComplexFrobeniusSq,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,
    norm_zero,zero_pow (by decide : 2≠0),Finset.sum_const_zero,add_zero]

theorem norm_det_crossoverBorder_diagonal_error_le
    (A Z : M) (D : P) (E : Q) (hZ : Z.trace=0)
    {H : ℝ} (hH : ginibreComplexFrobeniusSq (Matrix.fromBlocks A D E (-(1:Matrix N N ℂ)))≤H)
    (hHZ : ginibreComplexFrobeniusSq (Matrix.fromBlocks (A+Z) D E (-(1:Matrix N N ℂ)))≤H) :
    ‖(Matrix.fromBlocks (1+A+Z) D E (0:Matrix N N ℂ)).det-
      (Matrix.fromBlocks (1+A) D E (0:Matrix N N ℂ)).det‖≤
      Real.exp ((Matrix.fromBlocks (A+Z) D E (-(1:Matrix N N ℂ))).trace.re+4*H+1)*
        Real.sqrt (ginibreComplexFrobeniusSq Z) := by
  let T : S := Matrix.fromBlocks A D E (-1)
  let U : S := Matrix.fromBlocks Z 0 0 0
  have hU : U.trace=0 := by
    simp only [U,Matrix.trace,Fintype.sum_sum_type,Matrix.diag_apply,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,Finset.sum_const_zero,add_zero]
    exact hZ
  have hTS : T+U=Matrix.fromBlocks (A+Z) D E (-(1:Matrix N N ℂ)) := by
    simp only [T,U,Matrix.fromBlocks_add,add_zero]
  have hM : 1+T=Matrix.fromBlocks (1+A) D E (0:Matrix N N ℂ) := by
    rw [← Matrix.fromBlocks_one]
    simp only [T,Matrix.fromBlocks_add,zero_add,add_neg_cancel]
  have hMU : 1+T+U=Matrix.fromBlocks (1+A+Z) D E (0:Matrix N N ℂ) := by
    rw [hM]
    simp only [U,Matrix.fromBlocks_add,add_zero]
  have hs := norm_det_one_add_sub_exp_trace_mul_le T U
  rw [hMU,hM,hU,Complex.exp_zero,one_mul,hTS,
    show ginibreComplexFrobeniusSq U=ginibreComplexFrobeniusSq Z from
      ginibreComplexFrobeniusSq_extend_zero Z] at hs
  refine hs.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.sqrt_nonneg _))
  linarith only [hH,hHZ]

end NHBandPoisson
