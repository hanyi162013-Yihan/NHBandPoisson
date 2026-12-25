module

public import NHBandPoisson.GinibreAugmentedGaugeNorm
public import NHBandPoisson.GinibreRingUngaugedInverse

/-! Freezing the gauged operator keeps the physical unitary gauge.
The inverse differences retain absolute row and column estimates. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k l : ℕ}
local notation "F" => Fin k
local notation "J" => Fin (l+1)
local notation "I" => J×(F×F)
local notation "G" => ComplexUnitary F
local notation "M" => Matrix I I ℂ
local notation "N" => Matrix (I⊕I) (I⊕I) ℂ

def crossoverRingUngaugeAugmented (u : J→G) (T : N) : N :=
  let V := ginibreRingSiteFlavorUnitary u
  (ginibreAugmentedLeftUnitary V).valᴴ*T*(ginibreAugmentedRightUnitary V).valᴴ

def crossoverRingUngaugeInverse (u : J→G) (T : N) : N :=
  let V := ginibreRingSiteFlavorUnitary u
  (ginibreAugmentedRightUnitary V).val*T*(ginibreAugmentedLeftUnitary V).val

theorem crossoverRingUngaugeAugmented_eq (g h R : J→Matrix F F ℂ) (u : J→G) (a : ℂ) :
    crossoverRingUngaugeAugmented u (ginibreRingGaugedAugmented g h R u a)=
      ginibreRingUngaugedAugmented g h R u a :=
  (ginibreRingUngaugedAugmented_eq_reversePairedGauge g h R u a).symm

theorem isUnit_det_crossoverRingUngaugeAugmented (u : J→G) (T : N) (hT : IsUnit T.det) :
    IsUnit (crossoverRingUngaugeAugmented u T).det := by
  have h (U : ComplexUnitary (I⊕I)) : IsUnit U.valᴴ.det := by
    apply isUnit_iff_ne_zero.mpr
    have hDet : U.valᴴ.det*U.val.det=1 := by
      rw [← Matrix.det_mul,complexUnitary_conjTranspose_mul U,Matrix.det_one]
    intro hZero
    rw [hZero,zero_mul] at hDet
    exact zero_ne_one hDet
  unfold crossoverRingUngaugeAugmented
  simp only [Matrix.det_mul]
  exact ((h _).mul hT).mul (h _)

theorem inv_crossoverRingUngaugeAugmented (u : J→G) (T : N) :
    (crossoverRingUngaugeAugmented u T)⁻¹=crossoverRingUngaugeInverse u T⁻¹ := by
  let V := ginibreRingSiteFlavorUnitary u
  let P := ginibreAugmentedLeftUnitary V
  let Q := ginibreAugmentedRightUnitary V
  have hP : (P.valᴴ)⁻¹=P.val := Matrix.inv_eq_right_inv (complexUnitary_conjTranspose_mul P)
  have hQ : (Q.valᴴ)⁻¹=Q.val := Matrix.inv_eq_right_inv (complexUnitary_conjTranspose_mul Q)
  change (P.valᴴ*T*Q.valᴴ)⁻¹=Q.val*T⁻¹*P.val
  rw [Matrix.mul_inv_rev,Matrix.mul_inv_rev,hP,hQ,Matrix.mul_assoc]

theorem crossoverRingUngaugeInverse_sub (u : J→G) (A B : N) :
    crossoverRingUngaugeInverse u (A-B)=crossoverRingUngaugeInverse u A-crossoverRingUngaugeInverse u B := by
  simp only [crossoverRingUngaugeInverse,Matrix.mul_sub,Matrix.sub_mul]

theorem norm_crossoverRingUngaugeInverse (u : J→G) [Nonempty F] (T : N) :
    ‖crossoverRingUngaugeInverse u T‖=‖T‖ := by
  unfold crossoverRingUngaugeInverse
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul]

private theorem ginibreRingSiteFlavorUnitary_sums_le (u : J→G) :
    let V := (ginibreRingSiteFlavorUnitary u).val
    (∀ i, (∑ j, ‖V i j‖)≤(k:ℝ)) ∧ (∀ i, (∑ j, ‖Vᴴ i j‖)≤(k:ℝ)) := by
  intro V
  refine ⟨fun i ↦ norm_ginibreRingFlavorDiagonal_row_sum_le _
    (fun j c d ↦ norm_complexUnitary_entry_le_one (u j) c d) i,?_⟩
  unfold V ginibreRingSiteFlavorUnitary
  rw [ginibreRingFlavorDiagonal_conjTranspose]
  exact fun i ↦ norm_ginibreRingFlavorDiagonal_row_sum_le _
    (fun j c d ↦ by simpa only [Matrix.conjTranspose_apply,norm_star] using
      norm_complexUnitary_entry_le_one (u j) d c) i

theorem norm_row_sum_ginibreAugmentedGauge_le (u : J→G) (hk : 0<k) :
    let V := ginibreRingSiteFlavorUnitary u
    let P := (ginibreAugmentedLeftUnitary V).val
    let Q := (ginibreAugmentedRightUnitary V).val
    (∀ i, (∑ j, ‖P i j‖)≤(k:ℝ)) ∧ (∀ i, (∑ j, ‖Pᴴ i j‖)≤(k:ℝ)) ∧
    (∀ i, (∑ j, ‖Q i j‖)≤(k:ℝ)) ∧ (∀ i, (∑ j, ‖Qᴴ i j‖)≤(k:ℝ)) := by
  intro V P Q
  have hOne (i : I) : ∑ j, ‖(1:M) i j‖≤(k:ℝ) := by
    simp only [Matrix.one_apply,apply_ite Norm.norm,norm_one,norm_zero,
      Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    exact_mod_cast hk
  obtain ⟨hU,hUH⟩ := ginibreRingSiteFlavorUnitary_sums_le u
  have hP : P=Matrix.fromBlocks (1:M) 0 0 V.val := rfl
  have hQ : Q=Matrix.fromBlocks V.valᴴ 0 0 (1:M) := rfl
  rw [hP,hQ,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_conjTranspose]
  refine ⟨?_,?_,?_,?_⟩ <;> rintro (i|i) <;>
    simp only [Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,norm_zero,
      Finset.sum_const_zero,add_zero,zero_add,Matrix.conjTranspose_one,Matrix.conjTranspose_zero,
      Matrix.conjTranspose_conjTranspose]
  all_goals first | exact hOne i | exact hU i | exact hUH i

set_option maxHeartbeats 1400000 in
theorem crossoverRingUngaugeInverse_sums_le (u : J→G) (hk : 0<k) (T : N) {C : ℝ} (hC : 0≤C)
    (hR : ∀ i, (∑ j, ‖T i j‖)≤C) (hD : ∀ j, (∑ i, ‖T i j‖)≤C) :
    let A := crossoverRingUngaugeInverse u T
    (∀ i, (∑ j, ‖A i j‖)≤(k:ℝ)^2*C) ∧
    (∀ j, (∑ i, ‖A i j‖)≤(k:ℝ)^2*C) := by
  intro A
  let V := ginibreRingSiteFlavorUnitary u
  let P := (ginibreAugmentedLeftUnitary V).val
  let Q := (ginibreAugmentedRightUnitary V).val
  obtain ⟨hP,hPH,hQ,hQH⟩ := norm_row_sum_ginibreAugmentedGauge_le u hk
  have hkt : 0≤(k:ℝ) := Nat.cast_nonneg _
  refine ⟨fun i ↦ ?_,fun j ↦ ?_⟩
  · change (∑ j, ‖(Q*T*P) i j‖)≤_
    exact (norm_mul_matrix_row_sum_le _ _ (norm_mul_matrix_row_sum_le _ _ hQ hR hC) hP hkt i).trans_eq
      (by ring)
  · have hAT : Aᴴ=Pᴴ*Tᴴ*Qᴴ := by
      change (Q*T*P)ᴴ=_
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    have hT : ∀ j,(∑ i,‖Tᴴ j i‖)≤C := fun j ↦ by
      simpa only [Matrix.conjTranspose_apply,norm_star] using hD j
    have h := norm_mul_matrix_row_sum_le _ _ (norm_mul_matrix_row_sum_le _ _ hPH hT hC) hQH hkt j
    rw [← hAT] at h
    simp only [Matrix.conjTranspose_apply,norm_star] at h
    exact h.trans_eq (by ring)

end NHBandPoisson
