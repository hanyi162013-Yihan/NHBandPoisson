module

public import NHBandPoisson.CrossoverPhysicalSpatialDefectCompression
public import NHBandPoisson.CrossoverPhysicalLocalRowEnvelope
public import NHBandPoisson.CrossoverSpatialAngularDefectBudget

/-! A centered special determinant bound that allows both radial and
angular defects, with a separate polynomial factor for each set. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l + 1)
local notation "F[" k "]" => Fin (k + 1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "P[" k "]" => F[k] × F[k]
local notation "I[" k "," l "]" => (J[l] × P[k]) ⊕ (J[l] × P[k])
local notation "X[" k "," l "]" => GinibreHermitianComponent (k + 1) → RingIncrements (l + 1)

private theorem crossoverSiteCost_prod_radial_union_angular_le {l k p : ℕ}
    (R : J[l] → M[k]) (S : Finset (J[l])) {r H : ℝ} (hr : 0 ≤ r) (hH : 1 ≤ H) :
    let D := crossoverWishartRadiusDefectSites r R
    (∏ i ∈ D ∪ S, (H * (1 + ‖R i‖)) ^ p) ≤
      (∏ i ∈ D, (H * (1 + ‖R i‖)) ^ p) * ((H * (2 + r)) ^ p) ^ S.card := by
  classical
  intro D
  rw [← Finset.union_sdiff_self_eq_union, Finset.prod_union Finset.disjoint_sdiff]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => by positivity)
  calc
    _ ≤ ∏ _i ∈ S \ D, (H * (2 + r)) ^ p := Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i hi => by
      have hNear : ‖R i - 1‖ ≤ r := by
        have h := (Finset.mem_sdiff.mp hi).2
        simpa [D, crossoverWishartRadiusDefectSites, crossoverWishartRadiusDefect, not_lt] using h
      have hNorm : ‖R i‖ ≤ 1 + r := by
        have h := norm_sub_le (R i - 1) (-(1 : M[k]))
        rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at h
        linarith only [h, hNear]
      apply pow_le_pow_left₀ (by positivity) _ p
      exact mul_le_mul_of_nonneg_left (by linarith only [hNorm]) (zero_le_one.trans hH))
    _ ≤ _ := by
      rw [Finset.prod_const]
      exact pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hH (by linarith)))
        (Finset.card_le_card Finset.sdiff_subset)

set_option maxHeartbeats 5100000 in
theorem exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_joint_defects_of_radii_at_zero (k : ℕ)
    {β τ θ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K B₀ : ℝ, 0 < d ∧ 0 ≤ K ∧ 1 ≤ B₀ ∧
    ∀ {l : ℕ}, 3 ≤ l + 1 → b ≤ l + 1 → ∀ (x : X[k,l]), x ∈ ginibreFrameClippingBox β →
    ∀ (z : F[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k]))
      (B D : M[k]) (a : J[l] → ℂ) (ε r q : ℝ),
    Matrix.diagonal z = (ε : ℂ) • D → 0 ≤ r → r ≤ d → 0 ≤ q → q ≤ d / 2 →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    (∀ i, ‖g i - 1‖ ≤ d) → (∀ i, ‖h i - 1‖ ≤ d) →
    ∀ (U : Matrix (J[l] × F[k]) (Fin ((k + 1) * l)) ℂ), Uᴴ * U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U * Uᴴ + V * Vᴴ = 1 →
    let S := crossoverWishartRadiusDefectSites r R
    let T := crossoverAngularRadiusDefectSites q Y
    let G := ginibreRingGaugedAugmented g h R Y 0
    let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) 0
    let G' := crossoverAugmentedReplaceRows G G₀ (S ∪ T)
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ) ^ Fintype.card (P[k])
    let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
    let M₁ := ginibreRingSpatialResidualBySite V B D a ε
    let H := B₀ * (1 + (l + 1 : ℝ)) ^ 2
    ‖ginibreRingSpatialSpecialRadialFactor z (fun i => (ε : ℂ) • (B - a i • 1)) a ε V U R Y / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ * ‖G'.det / G₀.det‖ *
        Real.exp (K * (1 + (j : ℝ)) + θ * ((l + 1 : ℝ) * ginibreComplexFrobeniusSq M₁)) *
        ((∏ i ∈ S, (H * (1 + ‖R i‖)) ^ Fintype.card (P[k] ⊕ P[k])) *
          ((H * (2 + r)) ^ Fintype.card (P[k] ⊕ P[k])) ^ T.card) := by
  obtain ⟨b, hb, d₀, C, K, hd₀, hC, hK, hSpecial⟩ := exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_clipped_rows
    k (show (0 : ℝ) < 1 by norm_num) hβ hτ hθ
  obtain ⟨d₁, C₁, hd₁, hC₁, hEntry⟩ := exists_ginibreRingGaugedAugmented_sub_flat_site_entry_bound k
  let d := min d₀ d₁
  let L := (k + 1 : ℝ) ^ 2 * (3 * (Fintype.card (P[k] ⊕ P[k]) : ℝ)) * C₁
  have hL₀ : 0 ≤ L := by positivity
  let B₀ := 2 + 4 * C * (Fintype.card (P[k] ⊕ P[k]) : ℝ) * (1 + L)
  have hB₀ : 1 ≤ B₀ := by
    unfold B₀
    have hNonneg : 0 ≤ 4 * C * (Fintype.card (P[k] ⊕ P[k]) : ℝ) * (1 + L) := by positivity
    linarith
  refine ⟨b, hb, d, K, B₀, lt_min hd₀ hd₁, hK, hB₀, ?_⟩
  intro l hL hbL x hx z R Y B D a ε r q hz hr hr₀ _hq hq₀ g h hg hh U hU V hV S T G G₀ G' Δ j M₁ H
  let sites := S ∪ T
  let rows := (Finset.univ : Finset (I[k,l])).filter (fun i => ginibreRingAugmentedSite i ∈ sites)
  let E := ginibreRingUngaugedAugmented g h R Y 0 - crossoverRingUngaugeAugmented Y G'
  have hR (i : J[l]) (hi : i ∉ sites) : ‖R i - (1 : M[k])‖ ≤ d₀ := by
    have hn : i ∉ S := fun hi' => hi (Finset.mem_union_left _ hi')
    exact (show ‖R i - (1 : M[k])‖ ≤ r from le_of_not_gt fun h => hn (by
      simp [S, crossoverWishartRadiusDefectSites, crossoverWishartRadiusDefect, h])).trans (hr₀.trans (min_le_left _ _))
  have hY (i : J[l]) (hi : i ∉ sites) (j : J[l]) (hj : cyclicBlockDistance i j ≤ 1) :
      ‖(Y i).val - (Y j).val‖ ≤ d₀ / 2 := by
    have hn : i ∉ T := fun hi' => hi (Finset.mem_union_right _ hi')
    exact (show ‖(Y i).val - (Y j).val‖ ≤ q from le_of_not_gt fun h =>
      hn ((mem_crossoverAngularRadiusDefectSites q Y i).mpr ⟨j, hj, h⟩)).trans
      (hq₀.trans (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)))
  have hSpecial' := hSpecial hL hbL x hx 0 (by simp) z R Y a B D ε sites
    (by simpa only [zero_smul, zero_add] using hz) (fun i => (hg i).trans (min_le_left _ _))
    (fun i => (hh i).trans (min_le_left _ _)) (by simpa using hR) hY U hU hV
  have hBand (i j : I[k,l]) (hFar : 1 < cyclicBlockDistance (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)) :
      (G - G') i j = 0 := by
    have hA := ginibreBandedWithin_ringGaugedAugmented g h R Y 0 i j hFar
    have hA₀ : G₀ i j = 0 := ginibreBandedWithin_ringGaugedAugmented _ _ _ _ _ i j hFar
    change G i j - (if ginibreRingAugmentedSite i ∈ sites then G₀ i j else G i j) = 0
    rw [show G i j = 0 from hA, hA₀, ite_self, sub_self]
  have hE₀ (i j : I[k,l]) : ‖(G - G') i j‖ ≤ C₁ * (1 + ‖R (ginibreRingAugmentedSite i)‖) := by
    change ‖G i j - (if ginibreRingAugmentedSite i ∈ sites then G₀ i j else G i j)‖ ≤ _
    split_ifs
    · exact hEntry g h R Y 0 (by simp) (fun i => (hg i).trans (min_le_right _ _))
        (fun i => (hh i).trans (min_le_right _ _)) i j
    · simp only [sub_self, norm_zero]; positivity
  have hE (i : I[k,l]) : ∑ j, ‖E i j‖ ≤ L * (1 + ‖R (ginibreRingAugmentedSite i)‖) := by
    have h := sum_norm_crossoverRingUngaugeAugmented_le_of_site_entry_bound Y (G - G')
      (fun i => C₁ * (1 + ‖R i‖)) (fun i => by positivity) hBand hE₀ i
    simpa only [E, G, crossoverRingUngaugeAugmented, Matrix.mul_sub, Matrix.sub_mul,
      ← crossoverRingUngaugeAugmented_eq, L, mul_assoc] using h
  have hProd := crossoverDefectRowProduct_le_site_product E sites (fun i => 1 + ‖R i‖)
    hC hL₀ (fun _ => le_add_of_nonneg_right (norm_nonneg _)) hE
  have hPoly : 2 ^ rows.card * (∏ i ∈ rows, (1 + (crossoverDefectRowRadius C rows E i)⁻¹)) ≤
      ∏ i ∈ sites, (H * (1 + ‖R i‖)) ^ Fintype.card (P[k] ⊕ P[k]) := by
    refine hProd.trans ?_
    have hB : 2 + 4 * C * (l + 1 : ℝ) * (Fintype.card (P[k] ⊕ P[k]) : ℝ) * (1 + L) ≤ H := by
      have h₁ : (1 : ℝ) ≤ (1 + (l + 1 : ℝ)) ^ 2 := one_le_pow₀ (le_add_of_nonneg_right (by positivity))
      have h₂ : (l + 1 : ℝ) ≤ (1 + (l + 1 : ℝ)) ^ 2 := by nlinarith [sq_nonneg (l + 1 : ℝ)]
      have h₃ := mul_le_mul_of_nonneg_left h₂
        (show 0 ≤ 4 * C * (Fintype.card (P[k] ⊕ P[k]) : ℝ) * (1 + L) by positivity)
      unfold H B₀
      nlinarith only [h₁, h₃]
    exact Finset.prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hB (by positivity)) _)
  have hSplit := crossoverSiteCost_prod_radial_union_angular_le (p := Fintype.card (P[k] ⊕ P[k])) R T hr
    (show 1 ≤ H from one_le_mul_of_one_le_of_one_le hB₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
  have hMain : ‖ginibreRingSpatialSpecialRadialFactor z (fun i => (ε : ℂ) • (B - a i • 1)) a ε V U R Y / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ * ‖G'.det / G₀.det‖ *
        Real.exp (K * (1 + (j : ℝ)) + θ * ((l + 1 : ℝ) * ginibreComplexFrobeniusSq M₁)) *
        (2 ^ rows.card * ∏ i ∈ rows, (1 + (crossoverDefectRowRadius C rows E i)⁻¹)) := by
    simpa only [zero_smul, zero_add, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using hSpecial'
  exact hMain.trans (mul_le_mul_of_nonneg_left (hPoly.trans hSplit) (by positivity))

set_option maxHeartbeats 5100000 in
theorem exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_joint_defects_at_zero (k : ℕ)
    {β τ θ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K B₀ : ℝ, 0 < d ∧ 0 ≤ K ∧ 1 ≤ B₀ ∧
    ∀ {l : ℕ}, 3 ≤ l + 1 → b ≤ l + 1 → ∀ (x : X[k,l]), x ∈ ginibreFrameClippingBox β →
    ∀ (z : F[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k]))
      (B D : M[k]) (a : J[l] → ℂ) (ε r : ℝ),
    Matrix.diagonal z = (ε : ℂ) • D → 0 ≤ r → r ≤ d →
    let g := ginibrePhysicalFrameBackward x
    let h := ginibrePhysicalFrameForward x
    (∀ i, ‖g i - 1‖ ≤ d) → (∀ i, ‖h i - 1‖ ≤ d) →
    ∀ (U : Matrix (J[l] × F[k]) (Fin ((k + 1) * l)) ℂ), Uᴴ * U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U * Uᴴ + V * Vᴴ = 1 →
    let S := crossoverWishartRadiusDefectSites r R
    let T := crossoverAngularRadiusDefectSites (d / 2) Y
    let G := ginibreRingGaugedAugmented g h R Y 0
    let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) 0
    let G' := crossoverAugmentedReplaceRows G G₀ (S ∪ T)
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ) ^ Fintype.card (P[k])
    let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
    let M₁ := ginibreRingSpatialResidualBySite V B D a ε
    let H := B₀ * (1 + (l + 1 : ℝ)) ^ 2
    ‖ginibreRingSpatialSpecialRadialFactor z (fun i => (ε : ℂ) • (B - a i • 1)) a ε V U R Y / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ * ‖G'.det / G₀.det‖ *
        Real.exp (K * (1 + (j : ℝ)) + θ * ((l + 1 : ℝ) * ginibreComplexFrobeniusSq M₁)) *
        ((∏ i ∈ S, (H * (1 + ‖R i‖)) ^ Fintype.card (P[k] ⊕ P[k])) *
          ((H * (2 + r)) ^ Fintype.card (P[k] ⊕ P[k])) ^ T.card) := by

  obtain ⟨b, hb, d, K, B₀, hd, hK, hB₀, H⟩ :=
    exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_joint_defects_of_radii_at_zero k hβ hτ hθ
  refine ⟨b, hb, d, K, B₀, hd, hK, hB₀, ?_⟩
  intro l hL hbL x hx z R Y B D a ε r hz hr hrd
  exact H hL hbL x hx z R Y B D a ε r (d / 2) hz hr hrd (by positivity) le_rfl

end NHBandPoisson
