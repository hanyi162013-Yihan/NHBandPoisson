module

public import NHBandPoisson.GinibreNormalCompressionCore

/-! A unit-determinant state transition can be kept as a block of the
determinant. The bound uses the one-step transition and the two local
couplings, even when the inverse transition is large. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

def ginibreRectangularEnergy {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) : ℝ :=
  ∑ j, ∑ i, ‖A i j‖^2

theorem ginibreRectangularEnergy_nonneg {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) : 0≤ginibreRectangularEnergy A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem ginibreRectangularEnergy_mul_le {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I I ℂ) (B : Matrix I J ℂ) :
    ginibreRectangularEnergy (A*B)≤‖A‖^2*ginibreRectangularEnergy B := by
  unfold ginibreRectangularEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  let x : EuclideanSpace ℂ I := (EuclideanSpace.equiv I ℂ).symm (B.col j)
  have h := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A x) 2
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at h
  exact h

theorem ginibreRectangularEnergy_adjoint {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) : ginibreRectangularEnergy Aᴴ=ginibreRectangularEnergy A := by
  simp only [ginibreRectangularEnergy,Matrix.conjTranspose_apply,Complex.star_def,Complex.norm_conj]
  exact Finset.sum_comm

theorem ginibreRectangularEnergy_neg {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) : ginibreRectangularEnergy (-A)=ginibreRectangularEnergy A := by
  simp only [ginibreRectangularEnergy,Matrix.neg_apply,norm_neg]

theorem ginibreRectangularEnergy_smul {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I J ℂ) (c : ℂ) : ginibreRectangularEnergy (c • A)=‖c‖^2*ginibreRectangularEnergy A := by
  simp only [ginibreRectangularEnergy,Matrix.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]

theorem ginibreRectangularEnergy_fromBlocks {I J K L : Type*} [Fintype I] [Fintype J]
    [Fintype K] [Fintype L] (A : Matrix I K ℂ) (B : Matrix I L ℂ)
    (C : Matrix J K ℂ) (D : Matrix J L ℂ) :
    ginibreRectangularEnergy (Matrix.fromBlocks A B C D)=
      ginibreRectangularEnergy A+ginibreRectangularEnergy C+
        (ginibreRectangularEnergy B+ginibreRectangularEnergy D) := by
  simp only [ginibreRectangularEnergy,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,
    Finset.sum_add_distrib]
  ring

theorem norm_det_mul_one_add_state_feedback_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (X : Matrix I I ℂ) (B : Matrix I J ℂ) (C : Matrix J I ℂ)
    (M : Matrix J J ℂ) (S : Matrix J I ℂ) (hMS : M*S=C) :
    ‖M.det‖ * ‖((1:Matrix I I ℂ)+X+B*S).det‖ ≤
      Real.exp (X.trace.re+(M-1).trace.re+
        (ginibreComplexFrobeniusSq X+ginibreRectangularEnergy B+
          ginibreRectangularEnergy C+ginibreComplexFrobeniusSq (M-1))/2) := by
  let D := Matrix.fromBlocks ((1:Matrix I I ℂ)+X) (-B) C M
  let T := Matrix.fromBlocks (1:Matrix I I ℂ) (0:Matrix I J ℂ) (-S) (1:Matrix J J ℂ)
  have hT : T.det=1 := by simp [T]
  have hD : D*T=Matrix.fromBlocks ((1:Matrix I I ℂ)+X+B*S) (-B) 0 M := by
    simp only [D,T,Matrix.fromBlocks_multiply,Matrix.mul_one,Matrix.mul_zero,zero_add,
      Matrix.neg_mul,Matrix.mul_neg,neg_neg,add_neg_cancel,hMS]
  have hDet := congrArg Matrix.det hD
  rw [Matrix.det_mul,hT,mul_one,Matrix.det_fromBlocks_zero₂₁] at hDet
  let Y := Matrix.fromBlocks X (-B) C (M-1)
  have hY : (1:Matrix (I⊕J) (I⊕J) ℂ)+Y=D := by
    rw [← Matrix.fromBlocks_one,Matrix.fromBlocks_add]
    simp only [D,zero_add,add_sub_cancel]
  have hTrace : Y.trace.re=X.trace.re+(M-1).trace.re := by
    simp only [Y,Matrix.trace,Matrix.diag_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₂,Complex.add_re]
  have hEnergy : ginibreComplexFrobeniusSq Y=
      ginibreComplexFrobeniusSq X+ginibreRectangularEnergy B+
        ginibreRectangularEnergy C+ginibreComplexFrobeniusSq (M-1) := by
    change ginibreRectangularEnergy Y=_
    unfold Y
    rw [ginibreRectangularEnergy_fromBlocks,ginibreRectangularEnergy_neg]
    change _=ginibreRectangularEnergy X+ginibreRectangularEnergy B+
      ginibreRectangularEnergy C+ginibreRectangularEnergy (M-1)
    ring
  rw [mul_comm,← norm_mul,← hDet,← hY]
  simpa only [hTrace,hEnergy] using norm_det_one_add_le_exp_ginibreTraceFrobenius Y

theorem norm_det_one_add_state_feedback_le {I J : Type*}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (X : Matrix I I ℂ) (B : Matrix I J ℂ) (C : Matrix J I ℂ)
    (M : Matrix J J ℂ) (S : Matrix J I ℂ) (hM : M.det=1) (hMS : M*S=C) :
    ‖((1:Matrix I I ℂ)+X+B*S).det‖ ≤
      Real.exp (X.trace.re+(M-1).trace.re+
        (ginibreComplexFrobeniusSq X+ginibreRectangularEnergy B+
          ginibreRectangularEnergy C+ginibreComplexFrobeniusSq (M-1))/2) := by
  simpa only [hM,norm_one,one_mul] using
    norm_det_mul_one_add_state_feedback_le X B C M S hMS

end NHBandPoisson
