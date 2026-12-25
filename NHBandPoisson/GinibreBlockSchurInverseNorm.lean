module

public import NHBandPoisson.GinibreBlockOperatorNorm
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A uniform inverse bound from block elimination and a Schur complement. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ

theorem isUnit_det_and_l2_norm_inv_ginibreFromBlocks_le
    (A B C D : M) (hA : IsUnit A.det) (hS : IsUnit (D-C*A⁻¹*B).det) :
    IsUnit (Matrix.fromBlocks A B C D).det ∧
      ‖(Matrix.fromBlocks A B C D)⁻¹‖ ≤
        (2+‖A⁻¹*B‖)*(‖A⁻¹‖+‖(D-C*A⁻¹*B)⁻¹‖)*(2+‖C*A⁻¹‖) := by
  let := Matrix.invertibleOfIsUnitDet A hA
  let S := D-C*A⁻¹*B
  let L : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks (1:M) 0 (C*A⁻¹) 1
  let R : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks (1:M) (A⁻¹*B) 0 1
  let E : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks A 0 0 S
  let L' : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks (1:M) 0 (-(C*A⁻¹)) 1
  let R' : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks (1:M) (-(A⁻¹*B)) 0 1
  let E' : Matrix (I ⊕ I) (I ⊕ I) ℂ := Matrix.fromBlocks A⁻¹ 0 0 S⁻¹
  have hF : Matrix.fromBlocks A B C D = L*E*R := by
    simpa [L,E,R,S,Matrix.invOf_eq_nonsing_inv] using
      Matrix.fromBlocks_eq_of_invertible₁₁ A B C D
  have hU : IsUnit (Matrix.fromBlocks A B C D).det := by
    rw [Matrix.det_fromBlocks₁₁,Matrix.invOf_eq_nonsing_inv]
    exact hA.mul hS
  have hLL : L*L'=1 := by
    simp [L,L',Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have hRR : R*R'=1 := by
    simp [R,R',Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  have hEE : E*E'=1 := by
    simp [E,E',Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,
      Matrix.mul_nonsing_inv _ hA,Matrix.mul_nonsing_inv _ (show IsUnit S.det from hS)]
  have hi : (Matrix.fromBlocks A B C D)⁻¹=R'*E'*L' := by
    apply Matrix.inv_eq_right_inv
    rw [hF,← Matrix.mul_assoc (L*E*R) (R'*E') L',
      ← Matrix.mul_assoc (L*E*R) R' E',Matrix.mul_assoc (L*E) R R',
      hRR,Matrix.mul_one,Matrix.mul_assoc L E E',hEE,Matrix.mul_one,hLL]
  have hR : ‖R'‖≤2+‖A⁻¹*B‖ := by
    calc
      _ ≤ ‖(1:M)‖+‖-(A⁻¹*B)‖+‖(0:M)‖+‖(1:M)‖ :=
        l2_norm_ginibreFromBlocks_le _ _ _ _
      _ = _ := by simp; ring
  have hL : ‖L'‖≤2+‖C*A⁻¹‖ := by
    calc
      _ ≤ ‖(1:M)‖+‖(0:M)‖+‖-(C*A⁻¹)‖+‖(1:M)‖ :=
        l2_norm_ginibreFromBlocks_le _ _ _ _
      _ = _ := by simp; ring
  have hE : ‖E'‖≤‖A⁻¹‖+‖S⁻¹‖ := by
    simpa using l2_norm_ginibreFromBlocks_le A⁻¹ 0 0 S⁻¹
  refine ⟨hU,?_⟩
  rw [hi]
  calc
    _ ≤ ‖R'*E'‖*‖L'‖ := norm_mul_le _ _
    _ ≤ (‖R'‖*‖E'‖)*‖L'‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ _ := by gcongr

end NHBandPoisson
