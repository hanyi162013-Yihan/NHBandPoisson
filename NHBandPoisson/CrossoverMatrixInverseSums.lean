module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Perturbations that are small in both maximum absolute row and
column sum preserve uniform inverse sums. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators NNReal Matrix.Norms.Operator

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
local notation "M" => Matrix I I ℂ

theorem matrix_linfty_opNorm_le_iff (A : M) {C : ℝ} (hC : 0≤C) :
    ‖A‖≤C ↔ ∀ i, (∑ j,‖A i j‖)≤C := by
  let c : ℝ≥0 := ⟨C,hC⟩
  rw [Matrix.linfty_opNorm_def]
  change (↑(Finset.univ.sup (fun i : I ↦ ∑ j : I, ‖A i j‖₊)):ℝ)≤(c:ℝ) ↔ _
  rw [NNReal.coe_le_coe,Finset.sup_le_iff]
  simp only [Finset.mem_univ,true_implies,← NNReal.coe_le_coe,NNReal.coe_sum,coe_nnnorm]
  rfl

set_option maxHeartbeats 1200000 in
private theorem isUnit_det_matrixPerturbed_and_linfty_inverse_le
    (A B : M) (hA : IsUnit A.det) {ρ : ℝ} (hρ : ρ<1) (hSmall : ‖A⁻¹‖*‖B-A‖≤ρ) :
    IsUnit B.det ∧ ‖B⁻¹‖≤(1-ρ)⁻¹*‖A⁻¹‖ := by
  let T := -(A⁻¹*(B-A))
  let C := (1:M)-T
  have hT : ‖T‖≤ρ := by
    unfold T
    rw [norm_neg]
    exact (norm_mul_le _ _).trans hSmall
  have hC : IsUnit C.det := by
    apply (Matrix.isUnit_iff_isUnit_det C).mp
    change IsUnit ((1:M)-T)
    rw [← Units.val_oneSub T (hT.trans_lt hρ)]
    exact (Units.oneSub T (hT.trans_lt hρ)).isUnit
  have hFactor : B=A*C := by
    dsimp only [C,T]
    rw [sub_neg_eq_add,Matrix.mul_add,Matrix.mul_one,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hA,
      Matrix.one_mul,add_sub_cancel]
  have hInv : B⁻¹=C⁻¹*A⁻¹ := by
    apply Matrix.inv_eq_right_inv
    rw [hFactor,Matrix.mul_assoc A C,← Matrix.mul_assoc C C⁻¹,
      Matrix.mul_nonsing_inv _ hC,Matrix.one_mul,Matrix.mul_nonsing_inv _ hA]
  have hCInv : C⁻¹=1+T*C⁻¹ := by
    have h : C⁻¹-T*C⁻¹=1 := by
      simpa only [C,Matrix.sub_mul,Matrix.one_mul] using Matrix.mul_nonsing_inv C hC
    exact sub_eq_iff_eq_add.mp h
  have hEst : ‖C⁻¹‖≤(1-ρ)⁻¹ := by
    have h := norm_add_le (1:M) (T*C⁻¹)
    rw [← hCInv,norm_one] at h
    have h' := h.trans (add_le_add le_rfl ((norm_mul_le T C⁻¹).trans
      (mul_le_mul_of_nonneg_right hT (norm_nonneg _))))
    rw [inv_eq_one_div]
    refine (le_div_iff₀ (sub_pos.mpr hρ)).mpr ?_
    nlinarith only [h']
  refine ⟨?_,?_⟩
  · rw [hFactor,Matrix.det_mul]
    exact hA.mul hC
  · rw [hInv]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hEst (norm_nonneg _))

set_option maxHeartbeats 1600000 in
theorem isUnit_det_matrixPerturbed_and_inverse_sums_le
    (A B : M) (hA : IsUnit A.det) {C ε : ℝ} (hC : 0≤C) (hε : 0≤ε)
    (hSmall : C*ε≤1/2)
    (hRow : ∀ i, (∑ j,‖A⁻¹ i j‖)≤C) (hCol : ∀ j, (∑ i,‖A⁻¹ i j‖)≤C)
    (hERow : ∀ i, (∑ j,‖(B-A) i j‖)≤ε) (hECol : ∀ j, (∑ i,‖(B-A) i j‖)≤ε) :
    IsUnit B.det ∧ (∀ i, (∑ j,‖B⁻¹ i j‖)≤2*C) ∧ (∀ j, (∑ i,‖B⁻¹ i j‖)≤2*C) := by
  have hAinv := (matrix_linfty_opNorm_le_iff A⁻¹ hC).mpr hRow
  have hE := (matrix_linfty_opNorm_le_iff (B-A) hε).mpr hERow
  obtain ⟨hB,hBInv⟩ := isUnit_det_matrixPerturbed_and_linfty_inverse_le A B hA
    (by norm_num : (1/2:ℝ)<1) ((mul_le_mul hAinv hE (norm_nonneg _) hC).trans hSmall)
  have hAT : IsUnit Aᵀ.det := by rwa [Matrix.det_transpose]
  have hAInvT : ‖(Aᵀ)⁻¹‖≤C := (matrix_linfty_opNorm_le_iff (Aᵀ)⁻¹ hC).mpr (by
    rw [← Matrix.transpose_nonsing_inv]
    exact hCol)
  have hET : ‖Bᵀ-Aᵀ‖≤ε := (matrix_linfty_opNorm_le_iff (Bᵀ-Aᵀ) hε).mpr (by
    rw [← Matrix.transpose_sub]
    exact hECol)
  obtain ⟨_,hBInvT⟩ := isUnit_det_matrixPerturbed_and_linfty_inverse_le Aᵀ Bᵀ hAT
    (by norm_num : (1/2:ℝ)<1) ((mul_le_mul hAInvT hET (norm_nonneg _) hC).trans hSmall)
  have hTwo : (1-(1/2:ℝ))⁻¹=2 := by norm_num
  rw [hTwo] at hBInv hBInvT
  have hRowB := (matrix_linfty_opNorm_le_iff B⁻¹ (mul_nonneg two_pos.le hC)).mp
    (hBInv.trans (mul_le_mul_of_nonneg_left hAinv two_pos.le))
  have hColB := (matrix_linfty_opNorm_le_iff (Bᵀ)⁻¹ (mul_nonneg two_pos.le hC)).mp
    (hBInvT.trans (mul_le_mul_of_nonneg_left hAInvT two_pos.le))
  rw [← Matrix.transpose_nonsing_inv] at hColB
  exact ⟨hB,hRowB,hColB⟩

end NHBandPoisson
