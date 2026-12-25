module

public import NHBandPoisson.GinibreRingAugmentedGauge
public import NHBandPoisson.GinibreRingAugmentedInverseSums

/-! The local inverse estimates survive the unitary gauge and supply
the off-diagonal sums used in the residual determinant estimate. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin k
local notation "I" => (J × (F × F))
local notation "M" => Matrix F F ℂ
local notation "A" => Matrix I I ℂ
local notation "U" => ComplexUnitary F

theorem norm_mul_matrix_row_sum_le {I₀ : Type*} [Fintype I₀] [DecidableEq I₀]
    (X Y : Matrix I₀ I₀ ℂ) {s t : ℝ} (hX : ∀ i, (∑ j, ‖X i j‖)≤s)
    (hY : ∀ i, (∑ j, ‖Y i j‖)≤t) (ht : 0≤t) (i : I₀) :
    (∑ j, ‖(X*Y) i j‖)≤s*t := by
  simp only [Matrix.mul_apply]
  calc
    _ ≤ ∑ j, ∑ m, (‖X i m‖*‖Y m j‖) := Finset.sum_le_sum fun j _ ↦ by
      simpa only [norm_mul] using norm_sum_le Finset.univ (fun m ↦ X i m*Y m j)
    _ = ∑ m, ‖X i m‖*(∑ j, ‖Y m j‖) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ m, ‖X i m‖*t :=
      Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hY m) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hX i) ht

theorem norm_ginibreRingFlavorDiagonal_row_sum_le (X : J → M)
    (h : ∀ i c d, ‖X i c d‖≤1) (i : I) :
    (∑ j, ‖ginibreRingFlavorDiagonal X i j‖)≤(k:ℝ) := by
  rcases i with ⟨i,c,d⟩
  let e := Equiv.prodAssoc J F F
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  change (∑ s : J × F, ∑ r : F, ‖(if (i,c)=s then X i else 0) d r‖)≤_
  simp only [Matrix.ite_apply,apply_ite Norm.norm,Matrix.zero_apply,norm_zero,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  calc
    _ ≤ ∑ _ : F, (1:ℝ) := Finset.sum_le_sum fun r _ ↦ h i d r
    _ = _ := by simp

set_option maxHeartbeats 7300000 in
theorem ginibreRingUngaugedAugmented_inverse_bound (g h R : J → M) (u : J → U) (a : ℂ)
    {C : ℝ} (hC : 0≤C) :
    let T := ginibreRingGaugedAugmented g h R u a
    let B := ginibreRingUngaugedAugmented g h R u a
    IsUnit T.det → ‖T⁻¹‖≤C →
    (∀ j, (∑ i, ‖T⁻¹ i j‖)≤C) → (∀ i, (∑ j, ‖T⁻¹ i j‖)≤C) →
    IsUnit B.det ∧ ‖B⁻¹‖≤C ∧
      (∀ j, (∑ i, ‖B⁻¹.toBlocks₂₁ i j‖)≤C) ∧
      (∀ i, (∑ j, ‖B⁻¹.toBlocks₁₂ i j‖)≤(k:ℝ)^2*C) := by
  intro T B hDet hInv hCol hRow
  let V := (ginibreRingSiteFlavorUnitary u).val
  let S := Matrix.fromBlocks (1:A) 0 0 V
  let P := Matrix.fromBlocks Vᴴ 0 0 (1:A)
  have hV₁ : V*Vᴴ=1 := Unitary.mul_star_self_of_mem (ginibreRingSiteFlavorUnitary u).property
  have hV₂ : Vᴴ*V=1 := Unitary.star_mul_self_of_mem (ginibreRingSiteFlavorUnitary u).property
  have hS : S∈Matrix.unitaryGroup (I ⊕ I) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change Sᴴ*S=1
    simp [S,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,hV₂]
  have hP : P∈Matrix.unitaryGroup (I ⊕ I) ℂ := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    change Pᴴ*P=1
    simp [P,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one,hV₁]
  have hPT : P*Pᴴ=1 := Unitary.mul_star_self_of_mem hP
  have hST : Sᴴ*S=1 := Unitary.star_mul_self_of_mem hS
  have hG : T=S*B*P := by
    unfold T
    rw [ginibreRingGaugedAugmented_eq,ginibreGaugedAugmentedOperator_eq]
    rfl
  have hDetB : IsUnit B.det := by
    unfold B
    rw [← det_ginibreRingGaugedAugmented_eq_ungauged]
    exact hDet
  have hBT : B=Sᴴ*T*Pᴴ := by
    rw [hG]
    simp only [Matrix.mul_assoc]
    rw [hPT,Matrix.mul_one,← Matrix.mul_assoc Sᴴ S B,hST,Matrix.one_mul]
  have hI : B⁻¹=P*T⁻¹*S := by
    apply Matrix.inv_eq_right_inv
    rw [hBT]
    have he : Pᴴ*P=1 := Unitary.star_mul_self_of_mem hP
    have hs : Sᴴ*S=1 := Unitary.star_mul_self_of_mem hS
    calc
      _ = Sᴴ*T*(Pᴴ*P)*T⁻¹*S := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [he,Matrix.mul_one,Matrix.mul_assoc Sᴴ T T⁻¹,
        Matrix.mul_nonsing_inv _ hDet,Matrix.mul_one,hs]
  have hN : ‖B⁻¹‖=‖T⁻¹‖ := by
    rw [hI,CStarRing.norm_mul_mem_unitary _ hS,CStarRing.norm_coe_unitary_mul (⟨P,hP⟩ : ComplexUnitary (I ⊕ I))]
  have hCol' (j : I) : (∑ i, ‖T⁻¹.toBlocks₂₁ i j‖)≤C := by
    have h := hCol (.inl j)
    rw [Fintype.sum_sum_type] at h
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans h
  have hRow' (i : I) : (∑ j, ‖T⁻¹.toBlocks₁₂ i j‖)≤C := by
    have h := hRow (.inl i)
    rw [Fintype.sum_sum_type] at h
    exact (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans h
  have h21 : B⁻¹.toBlocks₂₁=T⁻¹.toBlocks₂₁ := by
    rw [hI,← Matrix.fromBlocks_toBlocks T⁻¹]
    simp only [P,S,Matrix.fromBlocks_multiply,Matrix.toBlocks₂₁,Matrix.fromBlocks_apply₂₁,
      Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
  have h12 : B⁻¹.toBlocks₁₂=Vᴴ*T⁻¹.toBlocks₁₂*V := by
    rw [hI,← Matrix.fromBlocks_toBlocks T⁻¹]
    simp only [P,S,Matrix.fromBlocks_multiply,Matrix.toBlocks₁₂,Matrix.fromBlocks_apply₁₂,
      Matrix.one_mul,Matrix.mul_one,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero]
    ext i j
    rfl
  refine ⟨hDetB,hN.trans_le hInv,fun j ↦ by rw [h21]; exact hCol' j,?_⟩
  have hV (i : I) : (∑ j, ‖V i j‖)≤(k:ℝ) :=
    norm_ginibreRingFlavorDiagonal_row_sum_le _ (fun i c d ↦ norm_complexUnitary_entry_le_one (u i) c d) i
  have hVh (i : I) : (∑ j, ‖Vᴴ i j‖)≤(k:ℝ) := by
    unfold V ginibreRingSiteFlavorUnitary
    rw [ginibreRingFlavorDiagonal_conjTranspose]
    exact norm_ginibreRingFlavorDiagonal_row_sum_le _
      (fun i c d ↦ by simpa only [Matrix.conjTranspose_apply,norm_star] using
        norm_complexUnitary_entry_le_one (u i) d c) i
  intro i
  rw [h12]
  refine (norm_mul_matrix_row_sum_le _ _ (norm_mul_matrix_row_sum_le _ _ hVh hRow' hC) hV
    (Nat.cast_nonneg k) i).trans_eq ?_
  ring

end NHBandPoisson
