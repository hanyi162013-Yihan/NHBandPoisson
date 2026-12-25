module

public import NHBandPoisson.CrossoverSchurPinSpecialGrowth
public import NHBandPoisson.GinibreResidualBlockNorms

/-! Trace cancellation for an off-diagonal base and a diagonal Schur
pin removes the square root of the matrix dimension from determinant
growth. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ
local notation "N" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ

theorem norm_det_add_sq_le_exp_relativeTrace (C E : M) (hC : IsUnit C.det) :
    ‖(C+E).det‖^2 ≤ ‖C.det‖^2 * Real.exp
      (2*(C⁻¹*E).trace.re + ‖C⁻¹‖^2*ginibreComplexFrobeniusSq E) := by
  let K := C⁻¹*E
  have he : C*(1+K)=C+E := by
    rw [Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hC,Matrix.one_mul]
  rw [← he,Matrix.det_mul,norm_mul,mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_det_one_add_le_exp_ginibreTraceFrobenius K) 2
  rw [← Real.exp_nat_mul] at ht
  apply ht.trans
  apply Real.exp_le_exp.mpr
  have hF := ginibreComplexFrobeniusSq_mul_le C⁻¹ E
  change ginibreComplexFrobeniusSq K ≤ _ at hF
  change (2:ℝ)*(K.trace.re+ginibreComplexFrobeniusSq K/2) ≤ 2*K.trace.re+_
  linarith

theorem trace_inv_offDiagonal_mul_diagonal (B C D E : M)
    (h : IsUnit (Matrix.fromBlocks (0:M) B C (0:M)).det) :
    ((Matrix.fromBlocks (0:M) B C (0:M))⁻¹ * Matrix.fromBlocks D 0 0 E).trace = 0 := by
  let A : N := Matrix.fromBlocks 0 B C 0
  let V := A⁻¹
  have hp : A*V = 1 := Matrix.mul_nonsing_inv _ h
  have hh : Matrix.fromBlocks (B*V.toBlocks₂₁) (B*V.toBlocks₂₂) (C*V.toBlocks₁₁)
      (C*V.toBlocks₁₂) = Matrix.fromBlocks (1:M) 0 0 (1:M) := by
    conv at hp => lhs; rhs; rw [← Matrix.fromBlocks_toBlocks V]
    simpa only [A,Matrix.fromBlocks_multiply,Matrix.zero_mul,zero_add,add_zero,Matrix.fromBlocks_one] using hp
  have h₁ := congrArg Matrix.toBlocks₁₁ hh
  have h₂ := congrArg Matrix.toBlocks₂₂ hh
  simp only [Matrix.toBlocks_fromBlocks₁₁] at h₁
  simp only [Matrix.toBlocks_fromBlocks₂₂] at h₂
  have hinv : A⁻¹ = Matrix.fromBlocks (0:M) V.toBlocks₁₂ V.toBlocks₂₁ (0:M) := by
    apply Matrix.inv_eq_right_inv
    simp only [A,Matrix.fromBlocks_multiply,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,h₁,h₂,Matrix.fromBlocks_one]
  change (A⁻¹*_).trace = 0
  rw [hinv,Matrix.fromBlocks_multiply,ginibreTrace_fromBlocks]
  simp

end NHBandPoisson
