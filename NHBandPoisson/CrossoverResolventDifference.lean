module

public import NHBandPoisson.CrossoverMatrixInverseSums
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The resolvent identity gives inverse-difference bounds simultaneously
in operator norm and in absolute row and column sums. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators NNReal

namespace NHBandPoisson

section Entrywise

open scoped Matrix.Norms.Operator

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ

omit [Nonempty I] in
theorem ginibreMatrix_inverse_sub_inverse (A B : M) (hA : IsUnit A.det) (hB : IsUnit B.det) :
    B⁻¹-A⁻¹=B⁻¹*(A-B)*A⁻¹ := by
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.nonsing_inv_mul _ hB,Matrix.one_mul,
    Matrix.mul_assoc B⁻¹ A A⁻¹,Matrix.mul_nonsing_inv _ hA,Matrix.mul_one]

private theorem row_sum_ginibreMatrix_inverse_sub_inverse_le (A B : M)
    (hA : IsUnit A.det) (hB : IsUnit B.det) {C D ε : ℝ} (hC : 0≤C) (hD : 0≤D) (hε : 0≤ε)
    (hR₁ : ∀ i, ∑ j, ‖A⁻¹ i j‖≤C) (hR₂ : ∀ i, ∑ j, ‖B⁻¹ i j‖≤D)
    (hR : ∀ i, ∑ j, ‖(A-B) i j‖≤ε) (i : I) :
    ∑ j, ‖(B⁻¹-A⁻¹) i j‖≤D*ε*C := by
  have hA₀ := (matrix_linfty_opNorm_le_iff A⁻¹ hC).mpr hR₁
  have hB₀ := (matrix_linfty_opNorm_le_iff B⁻¹ hD).mpr hR₂
  have hE := (matrix_linfty_opNorm_le_iff (A-B) hε).mpr hR
  apply (matrix_linfty_opNorm_le_iff _ (mul_nonneg (mul_nonneg hD hε) hC)).mp _ i
  rw [ginibreMatrix_inverse_sub_inverse A B hA hB]
  exact (norm_mul_le _ _).trans
    (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hB₀ hE (norm_nonneg _) hD))
      hA₀ (norm_nonneg _) (mul_nonneg hD hε))

theorem ginibreMatrix_inverse_sub_inverse_sums_le (A B : M)
    (hA : IsUnit A.det) (hB : IsUnit B.det) {C D ε : ℝ} (hC : 0≤C) (hD : 0≤D) (hε : 0≤ε)
    (hR₁ : ∀ i, ∑ j, ‖A⁻¹ i j‖≤C) (hR₂ : ∀ i, ∑ j, ‖B⁻¹ i j‖≤D)
    (hC₁ : ∀ j, ∑ i, ‖A⁻¹ i j‖≤C) (hC₂ : ∀ j, ∑ i, ‖B⁻¹ i j‖≤D)
    (hR : ∀ i, ∑ j, ‖(A-B) i j‖≤ε) (hCol : ∀ j, ∑ i, ‖(A-B) i j‖≤ε) :
    (∀ i, ∑ j, ‖(B⁻¹-A⁻¹) i j‖≤D*ε*C) ∧ (∀ j, ∑ i, ‖(B⁻¹-A⁻¹) i j‖≤D*ε*C) := by
  refine ⟨row_sum_ginibreMatrix_inverse_sub_inverse_le A B hA hB hC hD hε hR₁ hR₂ hR,?_⟩
  have h := row_sum_ginibreMatrix_inverse_sub_inverse_le Aᵀ Bᵀ
    (by rwa [Matrix.det_transpose]) (by rwa [Matrix.det_transpose]) hC hD hε
    (by simpa only [← Matrix.transpose_nonsing_inv,Matrix.transpose_apply] using hC₁)
    (by simpa only [← Matrix.transpose_nonsing_inv,Matrix.transpose_apply] using hC₂)
    (by simpa only [← Matrix.transpose_sub,Matrix.transpose_apply] using hCol)
  simpa only [← Matrix.transpose_nonsing_inv,← Matrix.transpose_sub,Matrix.transpose_apply] using h

end Entrywise

section L2

open scoped Matrix.Norms.L2Operator

theorem norm_ginibreMatrix_inverse_sub_inverse_le
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (A B : Matrix I I ℂ)
    (hA : IsUnit A.det) (hB : IsUnit B.det) :
    ‖B⁻¹-A⁻¹‖≤‖B⁻¹‖*‖A-B‖*‖A⁻¹‖ := by
  rw [ginibreMatrix_inverse_sub_inverse A B hA hB]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

end L2

end NHBandPoisson
