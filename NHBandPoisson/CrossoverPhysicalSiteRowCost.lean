module

public import NHBandPoisson.CrossoverPhysicalAugmentedDefectGauge
public import NHBandPoisson.CrossoverDefectRowRadius

/-! A sitewise entry envelope produces a polynomial cost per replaced
site in the augmented determinant comparison. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "P" => F × F
local notation "I" => (J × P) ⊕ (J × P)
local notation "M" => Matrix I I ℂ

private theorem ginibreAugmentedLeftGauge_adjoint_apply_eq_zero_of_site_ne
    (u : J → ComplexUnitary F) (p q : I) (h : ginibreRingAugmentedSite p ≠ ginibreRingAugmentedSite q) :
    (ginibreAugmentedLeftUnitary (ginibreRingSiteFlavorUnitary u)).valᴴ p q = 0 := by
  let U := ginibreRingSiteFlavorUnitary u
  change (Matrix.fromBlocks 1 0 0 U.val)ᴴ p q = 0
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one, Matrix.conjTranspose_zero]
  rcases p with p | p <;> rcases q with q | q
  · exact Matrix.one_apply_ne (fun he => h (congrArg Prod.fst he))
  · simp
  · simp
  · have hp : q.1 ≠ p.1 := Ne.symm h
    have hPair : (q.1, q.2.1) ≠ (p.1, p.2.1) := fun he => hp (congrArg (fun t : J × F => t.1) he)
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.conjTranspose_apply, U, ginibreRingSiteFlavorUnitary,
      ginibreRingFlavorDiagonal, ginibreRingFlavorBlocks, hPair, ite_false, Matrix.zero_apply, star_zero]

set_option maxHeartbeats 1700000 in
theorem sum_norm_crossoverRingUngaugeAugmented_le_of_site_entry_bound
    (u : J → ComplexUnitary F) (E : M) (w : J → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hBand : ginibreBandedWithin (fun i j => cyclicBlockDistance
      (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)) 1 E)
    (hEntry : ∀ i j, ‖E i j‖ ≤ w (ginibreRingAugmentedSite i)) (i : I) :
    ∑ j, ‖crossoverRingUngaugeAugmented u E i j‖ ≤
      (k + 1 : ℝ) ^ 2 * (3 * (Fintype.card (P ⊕ P) : ℝ)) * w (ginibreRingAugmentedSite i) := by
  let e : J × (P ⊕ P) ≃ I := Equiv.prodSumDistrib _ _ _
  have he (i : J × (P ⊕ P)) : ginibreRingAugmentedSite (e i) = i.1 := by
    rcases i with ⟨i, f | f⟩ <;> rfl
  let c := 3 * (Fintype.card (P ⊕ P) : ℝ)
  have hE (i : I) : ∑ j, ‖E i j‖ ≤ c * w (ginibreRingAugmentedSite i) := by
    rw [← Equiv.sum_comp e]
    have h := sum_ginibrePeriodicBandWeights_le (ginibreRingAugmentedSite i) 1 (fun j => ‖E i (e j)‖)
      (hw _) (fun j => hEntry i (e j)) (fun j hj => by
        rw [hBand i (e j) (by simpa only [he] using hj), norm_zero])
    simpa only [c, Nat.cast_one, show (2 : ℝ) * 1 + 1 = 3 by norm_num] using h
  let U := ginibreRingSiteFlavorUnitary u
  let L := (ginibreAugmentedLeftUnitary U).valᴴ
  let R := (ginibreAugmentedRightUnitary U).valᴴ
  obtain ⟨_, hL, _, hR⟩ := norm_row_sum_ginibreAugmentedGauge_le u (Nat.succ_pos k)
  have hLE (i : I) : ∑ j, ‖(L * E) i j‖ ≤ (k + 1 : ℝ) * (c * w (ginibreRingAugmentedSite i)) := by
    simp only [Matrix.mul_apply]
    calc
      _ ≤ ∑ j, ∑ m, ‖L i m‖ * ‖E m j‖ := Finset.sum_le_sum fun j _ => by
        simpa only [norm_mul] using norm_sum_le Finset.univ (fun m => L i m * E m j)
      _ = ∑ m, ‖L i m‖ * (∑ j, ‖E m j‖) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
      _ ≤ ∑ m, ‖L i m‖ * (c * w (ginibreRingAugmentedSite i)) := by
        apply Finset.sum_le_sum
        intro m _
        by_cases hm : ginibreRingAugmentedSite i = ginibreRingAugmentedSite m
        · rw [hm]; exact mul_le_mul_of_nonneg_left (hE m) (norm_nonneg _)
        · rw [show L i m = 0 from ginibreAugmentedLeftGauge_adjoint_apply_eq_zero_of_site_ne u i m hm,
            norm_zero, zero_mul, zero_mul]
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_succ] using hL i)
          (mul_nonneg (by positivity) (hw _))
  change ∑ j, ‖(L * E * R) i j‖ ≤ _
  simp only [Matrix.mul_apply]
  calc
    _ ≤ ∑ j, ∑ m, ‖(L * E) i m‖ * ‖R m j‖ := Finset.sum_le_sum fun j _ => by
      simpa only [norm_mul, Matrix.mul_apply] using norm_sum_le Finset.univ (fun m => (L * E) i m * R m j)
    _ = ∑ m, ‖(L * E) i m‖ * (∑ j, ‖R m j‖) := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ m, ‖(L * E) i m‖ * (k + 1 : ℝ) := Finset.sum_le_sum fun m _ =>
      mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_succ] using hR m) (norm_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (hLE i) (by positivity)).trans_eq (by unfold c; ring)

set_option maxHeartbeats 2300000 in
theorem crossoverDefectRowProduct_le_site_product (E : M) (D : Finset J) (w : J → ℝ)
    {C L : ℝ} (hC : 0 < C) (hL : 0 ≤ L) (hw : ∀ i, 1 ≤ w i)
    (hEntry : ∀ i, ∑ j, ‖E i j‖ ≤ L * w (ginibreRingAugmentedSite i)) :
    let S := (Finset.univ : Finset I).filter (fun i => ginibreRingAugmentedSite i ∈ D)
    let H := 2 + 4 * C * (l + 1 : ℝ) * (Fintype.card (P ⊕ P) : ℝ) * (1 + L)
    2 ^ S.card * (∏ i ∈ S, (1 + (crossoverDefectRowRadius C S E i)⁻¹)) ≤
      ∏ i ∈ D, (H * w i) ^ Fintype.card (P ⊕ P) := by
  classical
  intro S H
  let e : J × (P ⊕ P) ≃ I := Equiv.prodSumDistrib _ _ _
  have he (i : J × (P ⊕ P)) : ginibreRingAugmentedSite (e i) = i.1 := by
    rcases i with ⟨i, p | p⟩ <;> rfl
  let Q := (l + 1 : ℝ) * (Fintype.card (P ⊕ P) : ℝ)
  have hQ : Q = (Fintype.card I : ℝ) := by
    unfold Q
    rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, Fintype.card_fin, Nat.cast_succ]
  have h₀ : 1 ≤ Q := by rw [hQ]; exact_mod_cast (Nat.succ_le_of_lt (Fintype.card_pos (α := I)))
  have hS : max (S.card : ℝ) 1 ≤ Q := max_le (by rw [hQ]; exact_mod_cast Finset.card_le_univ S) h₀
  have hPoint (i : I) : 2 * (1 + (crossoverDefectRowRadius C S E i)⁻¹) ≤ H * w (ginibreRingAugmentedSite i) := by
    let s := ginibreRingAugmentedSite i
    have hSum : 1 + ∑ j, ‖E i j‖ ≤ (1 + L) * w s := by nlinarith only [hEntry i, hw s]
    have hW : 0 ≤ w s := zero_le_one.trans (hw s)
    unfold crossoverDefectRowRadius
    rw [inv_div, div_inv_eq_mul]
    calc
      _ ≤ 2 * (1 + ((1 + L) * w s) * (2 * C * Q)) := by
        exact mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul hSum (mul_le_mul_of_nonneg_left hS (by positivity)) (by positivity)
            (mul_nonneg (by positivity) hW)) 1) (by norm_num)
      _ ≤ _ := by
        change _ ≤ (2 + 4 * C * (l + 1 : ℝ) * (Fintype.card (P ⊕ P) : ℝ) * (1 + L)) * w s
        unfold Q
        nlinarith only [hw s]
  calc
    _ = ∏ i ∈ S, 2 * (1 + (crossoverDefectRowRadius C S E i)⁻¹) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ ∏ i ∈ S, H * w (ginibreRingAugmentedSite i) := Finset.prod_le_prod₀
      (fun i _ => mul_nonneg (by norm_num) (add_nonneg zero_le_one
        (inv_nonneg.mpr (crossoverDefectRowRadius_pos hC S E i).le))) (fun i _ => hPoint i)
    _ = _ := by
      unfold S
      rw [Finset.prod_filter, ← Equiv.prod_comp e]
      simp only [he, Fintype.prod_prod_type]
      simp_rw [Finset.prod_ite_irrel, Finset.prod_const, Finset.card_univ, one_pow]
      rw [← Finset.prod_filter]
      congr 1
      ext i
      simp

end NHBandPoisson
