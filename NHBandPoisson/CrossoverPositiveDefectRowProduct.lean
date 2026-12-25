module

public import NHBandPoisson.CrossoverPositiveSpecialCoefficients

/-! Replacing rows at positive, radial or angular failures costs one
local frame polynomial per replaced site. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l+1)
local notation "F" => Fin (k+1)
local notation "M" => Matrix F F ℂ
local notation "P" => F × F
local notation "I" => (J × P) ⊕ (J × P)

set_option maxHeartbeats 3800000 in
theorem crossoverPhysicalDefectRowProduct_le_local_frame_polynomial
    (g h R : J → M) (Y : J → ComplexUnitary F) (D : Finset J)
    {s : ℂ} {δ C : ℝ} (hδ : 0 < δ) (hs : δ ≤ 1-‖s‖^2) (hC : 0 < C) :
    let G := ginibreRingGaugedAugmented g h R Y s
    let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) s
    let E := crossoverRingUngaugeAugmented Y (G-crossoverAugmentedReplaceRows G G₀ D)
    let rows := (Finset.univ : Finset I).filter (fun i => ginibreRingAugmentedSite i ∈ D)
    let p := Fintype.card (P ⊕ P)
    let L := 7*(k+1:ℝ)^2*(3*(p:ℝ))
    let H := 2+4*C*(l+1:ℝ)*(p:ℝ)*(1+L)
    let B (i : J) := (1+‖g i‖+‖h i‖)^4
    2 ^ rows.card * (∏ i ∈ rows, (1+(crossoverDefectRowRadius C rows E i)⁻¹)) ≤
      ∏ i ∈ D, (H*(B i*B (finRotate (l+1) i)*(1+‖R i‖)))^p := by
  intro G G₀ E rows p L H B
  let G' := crossoverAugmentedReplaceRows G G₀ D
  let b (i : J) := B i*B (finRotate (l+1) i)*(1+‖R i‖)
  have hB (i : J) : 1 ≤ B i :=
    one_le_pow₀ (by linarith only [norm_nonneg (g i),norm_nonneg (h i)])
  have hb (i : J) : 1 ≤ b i := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (hB i) (hB _)) (le_add_of_nonneg_right (norm_nonneg _))
  have hs₁ : ‖s‖ ≤ 1 := by nlinarith only [hs,hδ,norm_nonneg s,sq_nonneg (‖s‖-1)]
  have hFlat := (isUnit_det_and_l2_norm_ginibreRingGaugedAugmentedFlat (l := l) (k := k+1) s hδ hs).2.1
  have hFlatBand : ginibreBandedWithin (fun (i j : I) => cyclicBlockDistance
      (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)) 1 G₀ :=
    ginibreBandedWithin_ringGaugedAugmented _ _ _ _ _
  have hBand : ginibreBandedWithin (fun (i j : I) => cyclicBlockDistance
      (ginibreRingAugmentedSite i) (ginibreRingAugmentedSite j)) 1 (G-G') := by
    intro i j hFar
    have hg := ginibreBandedWithin_ringGaugedAugmented g h R Y s i j hFar
    change G i j - (if ginibreRingAugmentedSite i ∈ D then G₀ i j else G i j) = 0
    rw [show G i j = 0 from hg,hFlatBand i j hFar,ite_self,sub_self]
  have hEntry (i j : I) : ‖(G-G') i j‖ ≤ 7*b (ginibreRingAugmentedSite i) := by
    change ‖G i j - (if ginibreRingAugmentedSite i ∈ D then G₀ i j else G i j)‖ ≤ _
    split_ifs
    · have hG : ‖G i j‖ ≤ 4*b (ginibreRingAugmentedSite i) :=
        (norm_ginibreRingGaugedAugmented_entry_le_local_frame g h R Y hs₁ i j).trans_eq (by
          dsimp only [B,b]
          ring)
      have hG₀ : ‖G₀ i j‖ ≤ 3 := (norm_entry_le_ginibreL2OperatorNorm _ _ _).trans hFlat
      exact (norm_sub_le _ _).trans ((add_le_add hG hG₀).trans (by linarith only [hb (ginibreRingAugmentedSite i)]))
    · rw [sub_self,norm_zero]
      exact mul_nonneg (by norm_num) (zero_le_one.trans (hb _))
  have hSum (i : I) : ∑ j, ‖E i j‖ ≤ L*b (ginibreRingAugmentedSite i) := by
    have h := sum_norm_crossoverRingUngaugeAugmented_le_of_site_entry_bound Y (G-G')
      (fun i => 7*b i) (fun i => mul_nonneg (by norm_num) (zero_le_one.trans (hb i))) hBand hEntry i
    exact h.trans_eq (by unfold L p; ring)
  exact crossoverDefectRowProduct_le_site_product E D b hC (by unfold L; positivity) hb hSum

end NHBandPoisson
