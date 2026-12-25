module

public import NHBandPoisson.CrossoverPositiveAugmentedRowLocality
public import NHBandPoisson.CrossoverRingUngaugeSums
public import NHBandPoisson.GinibreRingAugmentedInverseSums

/-! The clipped inverse has summable rows and columns after undoing the
site gauge, which preserves the support of exceptional rows. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J[" l "]" => Fin (l + 1)
local notation "P[" k "]" => Fin (k + 1) × Fin (k + 1)
local notation "I[" k "," l "]" => (J[l] × P[k]) ⊕ (J[l] × P[k])
local notation "M[" k "," l "]" => Matrix (I[k,l]) (I[k,l]) ℂ

theorem crossoverRingUngaugeAugmented_preserves_zero_site_rows
    (u : J[l] → ComplexUnitary (Fin (k + 1))) (A : M[k,l]) (D : Finset (J[l]))
    (hA : ∀ i, ginibreRingAugmentedSite i ∉ D → ∀ j, A i j = 0) :
    ∀ i, ginibreRingAugmentedSite i ∉ D → ∀ j, crossoverRingUngaugeAugmented u A i j = 0 := by
  intro i hi j
  let U := ginibreRingSiteFlavorUnitary u
  let L := (ginibreAugmentedLeftUnitary U).valᴴ
  let R := (ginibreAugmentedRightUnitary U).valᴴ
  have hLocal (p q : I[k,l]) (h : ginibreRingAugmentedSite p ≠ ginibreRingAugmentedSite q) : L p q = 0 := by
    have hL : L = Matrix.fromBlocks 1 0 0 U.valᴴ := by
      change (Matrix.fromBlocks 1 0 0 U.val)ᴴ = _
      simp only [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero]
    rw [hL]
    rcases p with p | p <;> rcases q with q | q
    · apply Matrix.one_apply_ne
      exact fun he => h (congrArg Prod.fst he)
    · simp
    · simp
    · have hp : q.1 ≠ p.1 := Ne.symm h
      have hPair : (q.1, q.2.1) ≠ (p.1, p.2.1) := fun he =>
        hp (congrArg (fun t : J[l] × Fin (k + 1) => t.1) he)
      simp only [Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply, U, ginibreRingSiteFlavorUnitary,
        ginibreRingFlavorDiagonal, ginibreRingFlavorBlocks, hPair, ite_false, Matrix.zero_apply, star_zero]
  have hZero (q : I[k,l]) : (L * A) i q = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro p _
    by_cases hp : ginibreRingAugmentedSite i = ginibreRingAugmentedSite p
    · rw [hA p (hp ▸ hi), mul_zero]
    · rw [hLocal i p hp, zero_mul]
  change (L * A * R) i j = 0
  simp only [Matrix.mul_apply, hZero, zero_mul, Finset.sum_const_zero]

theorem crossoverRingUngaugeAugmented_replaceRows_row_support
    (u : J[l] → ComplexUnitary (Fin (k + 1))) (A B : M[k,l]) (D : Finset (J[l]))
    (i : I[k,l]) (hi : ginibreRingAugmentedSite i ∉ D) (j : I[k,l]) :
    (crossoverRingUngaugeAugmented u A - crossoverRingUngaugeAugmented u (crossoverAugmentedReplaceRows A B D)) i j = 0 := by
  have h := crossoverRingUngaugeAugmented_preserves_zero_site_rows u (A - crossoverAugmentedReplaceRows A B D) D
    (crossoverAugmentedReplaceRows_row_support A B D) i hi j
  simpa only [crossoverRingUngaugeAugmented, Matrix.mul_sub, Matrix.sub_mul] using h

private theorem geometric_of_shifted_half_decay {b : ℝ} (hb : 0 < b) (hb₁ : b < 1) (d : ℕ) :
    b ^ ((d - 1) / 2) ≤ b⁻¹ * (Real.sqrt b) ^ d := by
  let ρ := Real.sqrt b
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ₁ : ρ ≤ 1 := Real.sqrt_le_one.mpr hb₁.le
  have hSq : ρ ^ 2 = b := Real.sq_sqrt hb.le
  have hd : d ≤ 2 * ((d - 1) / 2) + 2 := by omega
  have h := pow_le_pow_of_le_one hρ hρ₁ hd
  rw [pow_add, pow_mul, hSq] at h
  have h₁ := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hb.le)
  calc
    _ = b⁻¹ * (b ^ ((d - 1) / 2) * b) := by rw [mul_comm (b ^ ((d - 1) / 2)), ← mul_assoc,
      inv_mul_cancel₀ hb.ne', one_mul]
    _ ≤ _ := h₁

set_option maxHeartbeats 2100000 in
theorem exists_crossoverAugmentedReplaceRows_ungauged_inverse_sums_of_local_frame (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {l : ℕ} (s : ℂ), δ ≤ 1 - ‖s‖ ^ 2 →
      ∀ (g h R : J[l] → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
        (u : J[l] → ComplexUnitary (Fin (k + 1))) (D : Finset (J[l])),
      (∀ i ∉ D, ∀ j, cyclicBlockDistance i j ≤ 1 → ‖g j - 1‖ ≤ d ∧ ‖h j - 1‖ ≤ d) →
      (∀ i ∉ D, ‖R i - ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) • 1‖ ≤ d) →
      (∀ i ∉ D, ∀ j, cyclicBlockDistance i j ≤ 1 → ‖(u i).val - (u j).val‖ ≤ d / 2) →
      let G := ginibreRingGaugedAugmented g h R u s
      let T := crossoverAugmentedReplaceRows G (ginibreRingGaugedAugmentedFlat l (k + 1) s) D
      let A := crossoverRingUngaugeAugmented u T
      IsUnit A.det ∧ ‖A.det‖ = ‖T.det‖ ∧
        (∀ i, ∑ j, ‖A⁻¹ i j‖ ≤ C) ∧ (∀ j, ∑ i, ‖A⁻¹ i j‖ ≤ C) := by
  obtain ⟨d,K,hd,hK,hInv⟩ := exists_crossoverAugmentedReplaceRows_inverse_of_local_frame k hδ
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  let b := 1 - ((4 * (2 * K)) ^ 2)⁻¹
  have hb : 0 < b := by
    unfold b
    have h : (1 : ℝ) < (4 * (2 * K)) ^ 2 := by nlinarith only [hK, sq_nonneg (K - 1)]
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  have hb₁ : b < 1 := sub_lt_self _ (by positivity)
  let ρ := Real.sqrt b
  have hρ : 0 ≤ ρ := Real.sqrt_nonneg _
  have hρ₁ : ρ < 1 := by simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt hb.le hb₁
  let q := 4 * (2 * K) ^ 2 * b⁻¹
  have hq : 0 < q := by positivity
  let B := 2 * (Fintype.card (P[k] ⊕ P[k]) : ℝ) * q * (1 - ρ)⁻¹
  have hB : 0 < B := by
    unfold B
    exact mul_pos (mul_pos (mul_pos (by norm_num) (by exact_mod_cast Fintype.card_pos)) hq) (inv_pos.mpr (sub_pos.mpr hρ₁))
  refine ⟨d, (k + 1 : ℝ) ^ 2 * B, hd, by positivity, ?_⟩
  intro l s hs g h R u D hLoc hR hu G T A
  have hs₁ : ‖s‖ ≤ 1 := by nlinarith only [hδ, hs, norm_nonneg s, sq_nonneg (‖s‖ - 1)]
  obtain ⟨hT, _, _, hDecay⟩ := hInv s hs₁ hs g h R u D hLoc hR hu
  let e : J[l] × (P[k] ⊕ P[k]) ≃ I[k,l] := Equiv.prodSumDistrib _ _ _
  have he (i : J[l] × (P[k] ⊕ P[k])) : ginibreRingAugmentedSite (e i) = i.1 := by
    rcases i with ⟨i, p | p⟩ <;> rfl
  have hGeo (i j : J[l] × (P[k] ⊕ P[k])) : ‖(T⁻¹.submatrix e e) i j‖ ≤ q * ρ ^ cyclicBlockDistance i.1 j.1 := by
    have h := hDecay (e i) (e j)
    simp only [he] at h
    exact h.trans ((mul_le_mul_of_nonneg_right (geometric_of_shifted_half_decay hb hb₁ _) (by positivity)).trans_eq
      (by unfold q ρ; ring))
  obtain ⟨hCol, hRow⟩ := sum_norm_cyclicMatrix_of_geometric_le (T⁻¹.submatrix e e) hρ hρ₁ hq.le hGeo
  have hTR (i : I[k,l]) : ∑ j, ‖T⁻¹ i j‖ ≤ B := by
    rw [← Equiv.sum_comp e]
    simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, B] using hRow (e.symm i)
  have hTC (j : I[k,l]) : ∑ i, ‖T⁻¹ i j‖ ≤ B := by
    rw [← Equiv.sum_comp e]
    simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, B] using hCol (e.symm j)
  refine ⟨isUnit_det_crossoverRingUngaugeAugmented u T hT, ?_, ?_⟩
  · simp only [A, crossoverRingUngaugeAugmented, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul,
      norm_star, norm_det_complexUnitary_eq_one, one_mul, mul_one]
  · simp only [A, inv_crossoverRingUngaugeAugmented]
    simpa only [Nat.cast_succ] using crossoverRingUngaugeInverse_sums_le u (Nat.succ_pos k) T⁻¹ hB.le hTR hTC

set_option maxHeartbeats 2100000 in
theorem exists_crossoverAugmentedReplaceRows_ungauged_inverse_sums (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {l : ℕ} (s : ℂ), δ ≤ 1 - ‖s‖ ^ 2 →
      ∀ (g h R : J[l] → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
        (u : J[l] → ComplexUnitary (Fin (k + 1))) (D : Finset (J[l])),
      (∀ i, ‖g i - 1‖ ≤ d) → (∀ i, ‖h i - 1‖ ≤ d) →
      (∀ i ∉ D, ‖R i - ((1 - ‖s‖ ^ 2 : ℝ) : ℂ) • 1‖ ≤ d) →
      (∀ i ∉ D, ∀ j, cyclicBlockDistance i j ≤ 1 → ‖(u i).val - (u j).val‖ ≤ d / 2) →
      let G := ginibreRingGaugedAugmented g h R u s
      let T := crossoverAugmentedReplaceRows G (ginibreRingGaugedAugmentedFlat l (k + 1) s) D
      let A := crossoverRingUngaugeAugmented u T
      IsUnit A.det ∧ ‖A.det‖ = ‖T.det‖ ∧
        (∀ i, ∑ j, ‖A⁻¹ i j‖ ≤ C) ∧ (∀ j, ∑ i, ‖A⁻¹ i j‖ ≤ C) := by
  obtain ⟨d,C,hd,hC,hInv⟩ := exists_crossoverAugmentedReplaceRows_ungauged_inverse_sums_of_local_frame k hδ
  refine ⟨d,C,hd,hC,?_⟩
  intro l s hs g h R u D hg hh
  exact hInv s hs g h R u D (fun _ _ j _ => ⟨hg j,hh j⟩)

end NHBandPoisson
