module

public import NHBandPoisson.CrossoverUnitaryCycleRepair
public import NHBandPoisson.CrossoverPhysicalLocalRowEnvelope
public import NHBandPoisson.CrossoverDefectDeterminant
public import NHBandPoisson.CrossoverSpatialAngularDefectBudget

/-! A comparison of the clipped determinant to a determinant on a
repaired angular cycle can be estimated from a sum of sitewise errors. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

theorem norm_det_ratio_le_exp_row_sum {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A E : Matrix I I ℂ) (hA : IsUnit A.det) {C : ℝ} (hC : ‖A⁻¹‖ ≤ C) :
    ‖(A + E).det / A.det‖ ≤ Real.exp (C * ∑ i, ∑ j, ‖E i j‖) := by
  have h₀ := norm_det_crossoverDefect_ratio_le_indexed A hA (1 : Matrix I I ℂ) E
  rw [Matrix.one_mul, norm_one, mul_one] at h₀
  refine h₀.trans ?_
  calc
    _ ≤ ∏ i, Real.exp (C * ∑ j, ‖E i j‖) := Finset.prod_le_prod₀
      (fun _ _ => by positivity) (fun i _ => by
        have hSum : 0 ≤ ∑ j : I, ‖E i j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
        refine ((add_le_add_right (mul_le_mul (norm_crossoverMatrixRow_le_sum_norm E i) hC
          (norm_nonneg _) hSum) 1).trans ?_)
        simpa only [mul_comm, add_comm] using Real.add_one_le_exp (C * ∑ j, ‖E i j‖))
    _ = _ := by rw [← Real.exp_sum, ← Finset.mul_sum]

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "P" => F × F
local notation "I" => (J × P) ⊕ (J × P)
local notation "M" => Matrix I I ℂ

set_option maxHeartbeats 1200000 in
theorem norm_det_augmented_ratio_le_exp_site_entry_sum (A B : M) (hA : IsUnit A.det)
    {C : ℝ} (hC : ‖A⁻¹‖ ≤ C) (w : J → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hBand : ginibreBandedWithin (fun i j => cyclicBlockDistance
      (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)) 1 (B - A))
    (hEntry : ∀ i j, ‖(B - A) i j‖ ≤ w (ginibreRingAugmentedSite i)) :
    ‖B.det / A.det‖ ≤ Real.exp (C * 3 * (Fintype.card (P ⊕ P) : ℝ) ^ 2 * ∑ i, w i) := by
  let e : J × (P ⊕ P) ≃ I := Equiv.prodSumDistrib _ _ _
  have he (i : J × (P ⊕ P)) : ginibreRingAugmentedSite (e i) = i.1 := by
    rcases i with ⟨i, x | x⟩ <;> rfl
  let D := (Fintype.card (P ⊕ P) : ℝ)
  have hRow (i : I) : ∑ j, ‖(B - A) i j‖ ≤ (3 * D) * w (ginibreRingAugmentedSite i) := by
    rw [← Equiv.sum_comp e]
    have h := sum_ginibrePeriodicBandWeights_le (ginibreRingAugmentedSite i) 1 (fun j => ‖(B - A) i (e j)‖)
      (hw _) (fun j => hEntry i (e j)) (fun j hj => by
        rw [hBand i (e j) (by simpa only [he] using hj), norm_zero])
    simpa only [D, Nat.cast_one, show (2 : ℝ) * 1 + 1 = 3 by norm_num] using h
  have hSum : ∑ i, ∑ j, ‖(B - A) i j‖ ≤ 3 * D ^ 2 * ∑ i, w i := by
    refine (Finset.sum_le_sum fun i _ => hRow i).trans_eq ?_
    rw [← Equiv.sum_comp e]
    simp only [he, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change ∑ i : J, D * (3 * D * w i) = _
    simp_rw [← mul_assoc]
    rw [← Finset.mul_sum]
    ring
  have h := norm_det_ratio_le_exp_row_sum A (B - A) hA hC
  rw [show A + (B - A) = B by abel] at h
  refine h.trans (Real.exp_le_exp.mpr ?_)
  exact (mul_le_mul_of_nonneg_left hSum ((norm_nonneg _).trans hC)).trans_eq (by unfold D; ring)

set_option maxHeartbeats 1600000 in
theorem norm_ginibreRingGaugedAugmented_sub_le_of_local_relative_at_zero
    (g h R S : J → Matrix F F ℂ) (Y Z : J → ComplexUnitary F) (i j : I)
    {K r η : ℝ} (hK : 0 ≤ K) (hr : 0 ≤ r) (hη : 0 ≤ η)
    (hCov : ∀ i, ‖ginibreLocalSpecialEdgeCovariance (g i) (h i)‖ ≤ K)
    (hR : ‖R (ginibreRingAugmentedSite i) - S (ginibreRingAugmentedSite i)‖ ≤ r)
    (hRel : ∀ p, cyclicBlockDistance (ginibreRingAugmentedSite i) p ≤ 1 →
      ‖ginibreRingRelativeUnitary Y (ginibreRingAugmentedSite i) p -
        ginibreRingRelativeUnitary Z (ginibreRingAugmentedSite i) p‖ ≤ η) :
    ‖(ginibreRingGaugedAugmented g h R Y 0 - ginibreRingGaugedAugmented g h S Z 0) i j‖ ≤ r + 2 * K * η := by
  rcases i with i | i <;> rcases j with j | j
  · change ‖(if i.1 = j.1 ∧ i.2.1 = j.2.1 then R i.1 i.2.2 j.2.2 else 0) -
        (if i.1 = j.1 ∧ i.2.1 = j.2.1 then S i.1 i.2.2 j.2.2 else 0)‖ ≤ _
    split_ifs
    · change ‖(R i.1 - S i.1) i.2.2 j.2.2‖ ≤ _
      exact ((norm_entry_le_ginibreL2OperatorNorm _ _ _).trans hR).trans (le_add_of_nonneg_right (by positivity))
    · simp only [sub_self, norm_zero]; positivity
  · simp only [Matrix.sub_apply, ginibreRingGaugedAugmented, zero_mul, sub_self, norm_zero]; positivity
  · simp only [Matrix.sub_apply, ginibreRingGaugedAugmented, star_zero, neg_zero, zero_mul, sub_self, norm_zero]; positivity
  · let N := finRotate (l + 1)
    let E (p : J) := ginibreLocalSpecialEdgeCovariance (g p) (h p)
    let f (q : J) := (ginibreRingRelativeUnitary Y i.1 q - ginibreRingRelativeUnitary Z i.1 q) i.2.2 j.2.2
    let a := E (N i.1) (Sum.inl i.2.1) (Sum.inl j.2.1)
    let b := E j.1 (Sum.inl i.2.1) (Sum.inr j.2.1)
    have hEq : (ginibreRingGaugedAugmented g h R Y 0 - ginibreRingGaugedAugmented g h S Z 0) (Sum.inr i) (Sum.inr j) =
        (if i.1 = j.1 then a * f (N i.1) else 0) + (if j.1 = N i.1 then b * f j.1 else 0) := by
      simp only [Matrix.sub_apply, ginibreRingGaugedAugmented, ginibreRingGaugedEdgeMatrix, N, f, a, b, E]
      split_ifs <;> ring
    have hF (p : J) (hp : cyclicBlockDistance i.1 p ≤ 1) : ‖f p‖ ≤ η :=
      (norm_entry_le_ginibreL2OperatorNorm (ginibreRingRelativeUnitary Y i.1 p -
        ginibreRingRelativeUnitary Z i.1 p) i.2.2 j.2.2).trans (hRel p hp)
    have hA : ‖a‖ ≤ K := (norm_entry_le_ginibreL2OperatorNorm (E (N i.1))
      (.inl i.2.1) (.inl j.2.1)).trans (hCov _)
    have hB : ‖b‖ ≤ K := (norm_entry_le_ginibreL2OperatorNorm (E j.1) (.inl i.2.1) (.inr j.2.1)).trans (hCov _)
    have hTerm₁ : ‖(if i.1 = j.1 then a * f (N i.1) else 0)‖ ≤ K * η := by
      split_ifs
      · rw [norm_mul]
        exact mul_le_mul hA (hF _ (cyclicBlockDistance_finRotate_le i.1)) (norm_nonneg _) hK
      · simp only [norm_zero]; positivity
    have hTerm₂ : ‖(if j.1 = N i.1 then b * f j.1 else 0)‖ ≤ K * η := by
      split_ifs with hj
      · have hj' : cyclicBlockDistance i.1 j.1 ≤ 1 := by rw [hj]; exact cyclicBlockDistance_finRotate_le i.1
        rw [norm_mul]
        exact mul_le_mul hB (hF _ hj') (norm_nonneg _) hK
      · simp only [norm_zero]; positivity
    rw [hEq]
    exact ((norm_add_le _ _).trans (add_le_add hTerm₁ hTerm₂)).trans (by linarith only [hr])

private theorem norm_ginibreRingRelativeUnitary_sub_one_eq (Y : J → ComplexUnitary F) (i j : J) :
    ‖ginibreRingRelativeUnitary Y i j - (1 : Matrix F F ℂ)‖ = ‖(Y i).val - (Y j).val‖ := by
  change ‖(Y i).val * (Y j).valᴴ - 1‖ = _
  rw [← complexUnitary_mul_conjTranspose (Y j), ← Matrix.sub_mul]
  change ‖((Y i).val - (Y j).val) * ((Y j)⁻¹).val‖ = _
  rw [CStarRing.norm_mul_coe_unitary]

set_option maxHeartbeats 10000000 in
theorem exists_crossoverClippedReference_det_ratio_le_repaired_of_superset (k : ℕ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {l : ℕ}
      (g h R : Fin (l + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
      (Y : Fin (l + 1) → ComplexUnitary (Fin (k + 1))) {r q : ℝ},
      0 ≤ r → r ≤ d → 0 ≤ q → q + Real.pi / (l + 1 : ℝ) ≤ d →
      (∀ i, ‖g i - 1‖ ≤ d) → (∀ i, ‖h i - 1‖ ≤ d) →
      ∀ (D : Finset (Fin (l + 1))),
      crossoverWishartRadiusDefectSites r R ∪ crossoverAngularRadiusDefectSites q Y ⊆ D →
      let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) 0
      let G' := crossoverAugmentedReplaceRows (ginibreRingGaugedAugmented g h R Y 0) G₀ D
      ∃ Z : Fin (l + 1) → ComplexUnitary (Fin (k + 1)),
      (∀ i j, cyclicBlockDistance i j ≤ 1 → ‖ginibreRingRelativeUnitary Z i j - 1‖ ≤ q + Real.pi / (l + 1 : ℝ)) ∧
      (∀ i j, cyclicBlockDistance i j ≤ 1 → ‖ginibreRingRelativeUnitary Y i j - 1‖ ≤ q →
        ‖ginibreRingRelativeUnitary Z i j - ginibreRingRelativeUnitary Y i j‖ ≤ Real.pi / (l + 1 : ℝ)) ∧
      let A := ginibreRingGaugedAugmented g h (crossoverWishartRadiusClip r R) Z 0
      IsUnit A.det ∧ ‖G'.det / A.det‖ ≤ Real.exp (C * (1 + (D.card : ℝ))) := by
  obtain ⟨d₀, K, hd₀, hK, hInv⟩ := exists_ginibreRingGaugedAugmented_inverse_on_local_chart (k + 1)
    (Nat.succ_pos k) (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨d₁, hd₁, hEntry⟩ := exists_ginibreRingGaugedAugmented_entry_near (k + 1) (Nat.succ_pos k)
    (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨d₂, hd₂, hCoeffs⟩ := exists_ginibreLocalSpecialCoefficients_near («F» := Fin (k + 1))
    (show (0 : ℝ) < 1 by norm_num)
  let d := min d₀ (min d₁ d₂)
  let Fiber := Fin (k + 1) × Fin (k + 1)
  let B := 1 + ‖ginibreLocalSpecialEdgeCovariance (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 1‖
  have hB : 0 < B := by unfold B; positivity
  let C₀ := (2 * K) * 3 * (Fintype.card (Fiber ⊕ Fiber) : ℝ) ^ 2
  have hC₀ : 0 < C₀ := by
    unfold C₀
    exact mul_pos (mul_pos (mul_pos two_pos (zero_lt_one.trans_le hK)) (by norm_num))
      (pow_pos (by exact_mod_cast Fintype.card_pos (α := Fiber ⊕ Fiber)) _)
  refine ⟨d, C₀ * (1 + 2 * B * Real.pi), lt_min hd₀ (lt_min hd₁ hd₂), by positivity, ?_⟩
  intro l g h R Y r q hr hrd hq hqd hg hh D hDefects G₀ G'
  let Site := Fin (l + 1)
  let Index := (Site × Fiber) ⊕ (Site × Fiber)
  let η := Real.pi / (l + 1 : ℝ)
  let R' := crossoverWishartRadiusClip r R
  obtain ⟨Z, hZ, hClose⟩ := exists_crossoverUnitary_cycle_with_repaired_relative_edges Y hq
  let A := ginibreRingGaugedAugmented g h R' Z 0
  have h₀ : d ≤ d₀ := min_le_left _ _
  have h₁ : d ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : d ≤ d₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hR (i : Site) : ‖R' i - 1‖ ≤ d := (norm_crossoverWishartRadiusClip_sub_one_le hr R i).trans hrd
  obtain ⟨hA, _, hInvA, _⟩ := hInv l 0 (by simp) g h R' Z
    (fun i => (hg i).trans h₀) (fun i => (hh i).trans h₀) (by simpa using fun i => (hR i).trans h₀)
    (fun i j hij => ((hZ i j hij).trans hqd).trans h₀)
  have hA' := hEntry l 0 (by simp) g h R' Z
    (fun i => (hg i).trans h₁) (fun i => (hh i).trans h₁) (by simpa using fun i => (hR i).trans h₁)
    (fun i j hij => ((hZ i j hij).trans hqd).trans h₁)
  have hCov (i : Site) : ‖ginibreLocalSpecialEdgeCovariance (g i) (h i)‖ ≤ B := by
    have hNearCov := (hCoeffs (g i) (h i) ((hg i).trans h₂) ((hh i).trans h₂)).2.2
    let X := ginibreLocalSpecialEdgeCovariance (g i) (h i)
    let X₀ := ginibreLocalSpecialEdgeCovariance (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) 1
    calc
      ‖X‖ = ‖X - X₀ + X₀‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left hNearCov _)
  let w (i : Site) := if i ∈ D then (1 : ℝ) else 2 * B * η
  have hw (i : Site) : 0 ≤ w i := by unfold w; split_ifs <;> positivity
  have hBand : ginibreBandedWithin (fun i j : Index => cyclicBlockDistance
      (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)) 1 (G' - A) := by
    intro i j hFar
    change (if ginibreRingAugmentedSite i ∈ D then G₀ i j else ginibreRingGaugedAugmented g h R Y 0 i j) - A i j = 0
    rw [show G₀ i j = 0 from ginibreBandedWithin_ringGaugedAugmented _ _ _ _ _ i j hFar,
      ginibreBandedWithin_ringGaugedAugmented g h R Y 0 i j hFar,
      show A i j = 0 from ginibreBandedWithin_ringGaugedAugmented g h R' Z 0 i j hFar, ite_self, sub_self]
  have hW (i j : Index) : ‖(G' - A) i j‖ ≤ w (ginibreRingAugmentedSite i) := by
    let p := ginibreRingAugmentedSite i
    change ‖(if p ∈ D then G₀ i j else ginibreRingGaugedAugmented g h R Y 0 i j) - A i j‖ ≤ w p
    by_cases hi : p ∈ D
    · rw [ite_eq_left hi, norm_sub_rev]
      exact (show ‖A i j - G₀ i j‖ ≤ 1 from hA' i j).trans_eq (ite_eq_left hi).symm
    · rw [ite_eq_right hi, show w p = 2 * B * η from ite_eq_right hi]
      have hp : ¬crossoverWishartRadiusDefect r R p := by
        intro hp
        exact hi (hDefects (Finset.mem_union_left _ (by simp [crossoverWishartRadiusDefectSites, hp])))
      have hRad : ‖R p - R' p‖ ≤ 0 := by simp [R', crossoverWishartRadiusClip, hp]
      have hU (q' : Site) (hq' : cyclicBlockDistance p q' ≤ 1) :
          ‖ginibreRingRelativeUnitary Y p q' - ginibreRingRelativeUnitary Z p q'‖ ≤ η := by
        rw [norm_sub_rev]
        apply hClose p q' hq'
        rw [norm_ginibreRingRelativeUnitary_sub_one_eq]
        exact le_of_not_gt fun h => hi (hDefects (Finset.mem_union_right _
          ((mem_crossoverAngularRadiusDefectSites q Y p).mpr ⟨q', hq', h⟩)))
      have hNorm := norm_ginibreRingGaugedAugmented_sub_le_of_local_relative_at_zero g h R R' Y Z i j
        hB.le (le_refl 0) (by positivity : 0 ≤ η) hCov hRad hU
      simpa only [Matrix.sub_apply, zero_add, A] using hNorm
  have hSum : ∑ i, w i ≤ (D.card : ℝ) + 2 * B * Real.pi := by
    calc
      _ ≤ ∑ i, ((if i ∈ D then (1 : ℝ) else 0) + 2 * B * η) := Finset.sum_le_sum fun i _ => by
        unfold w; split_ifs <;> linarith only [show 0 ≤ 2 * B * η by positivity]
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, show Finset.univ.filter (· ∈ D) = D from by ext i; simp]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_succ, nsmul_eq_mul, mul_one]
        unfold η
        field_simp
  refine ⟨Z, hZ, hClose, hA, ?_⟩
  refine (norm_det_augmented_ratio_le_exp_site_entry_sum A G' hA hInvA w hw hBand hW).trans (Real.exp_le_exp.mpr ?_)
  change C₀ * (∑ i, w i) ≤ C₀ * (1 + 2 * B * Real.pi) * (1 + (D.card : ℝ))
  rw [mul_assoc C₀ (1 + 2 * B * Real.pi) (1 + (D.card : ℝ))]
  refine mul_le_mul_of_nonneg_left (hSum.trans ?_) hC₀.le
  nlinarith only [Nat.cast_nonneg (α := ℝ) D.card, mul_nonneg (show 0 ≤ 2 * B * Real.pi by positivity)
    (Nat.cast_nonneg (α := ℝ) D.card)]

set_option maxHeartbeats 10000000 in
theorem exists_crossoverClippedReference_det_ratio_le_repaired (k : ℕ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧ ∀ {l : ℕ}
      (g h R : Fin (l + 1) → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
      (Y : Fin (l + 1) → ComplexUnitary (Fin (k + 1))) {r q : ℝ},
      0 ≤ r → r ≤ d → 0 ≤ q → q + Real.pi / (l + 1 : ℝ) ≤ d →
      (∀ i, ‖g i - 1‖ ≤ d) → (∀ i, ‖h i - 1‖ ≤ d) →
      let D := crossoverWishartRadiusDefectSites r R ∪ crossoverAngularRadiusDefectSites q Y
      let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) 0
      let G' := crossoverAugmentedReplaceRows (ginibreRingGaugedAugmented g h R Y 0) G₀ D
      ∃ Z : Fin (l + 1) → ComplexUnitary (Fin (k + 1)),
      (∀ i j, cyclicBlockDistance i j ≤ 1 → ‖ginibreRingRelativeUnitary Z i j - 1‖ ≤ q + Real.pi / (l + 1 : ℝ)) ∧
      (∀ i j, cyclicBlockDistance i j ≤ 1 → ‖ginibreRingRelativeUnitary Y i j - 1‖ ≤ q →
        ‖ginibreRingRelativeUnitary Z i j - ginibreRingRelativeUnitary Y i j‖ ≤ Real.pi / (l + 1 : ℝ)) ∧
      let A := ginibreRingGaugedAugmented g h (crossoverWishartRadiusClip r R) Z 0
      IsUnit A.det ∧ ‖G'.det / A.det‖ ≤ Real.exp (C * (1 + (D.card : ℝ))) := by
  obtain ⟨d,C,hd,hC,hCompare⟩ := exists_crossoverClippedReference_det_ratio_le_repaired_of_superset k
  refine ⟨d,C,hd,hC,?_⟩
  intro l g h R Y r q hr hrd hq hqd hg hh D
  exact hCompare g h R Y hr hrd hq hqd hg hh D (fun _ hi => hi)

end NHBandPoisson
