module

public import NHBandPoisson.CrossoverBulkClippedRegularDeterminant
public import NHBandPoisson.CrossoverBulkRepairedReference
public import NHBandPoisson.CrossoverPhysicalClippedReferenceComparison
public import NHBandPoisson.CrossoverRepairedAngularEnergy
public import NHBandPoisson.CrossoverWishartClippedRadialMoments

/-! The clipped spatial reference pays local energies and the
positive cost of the removed increments. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k + 1)
local notation "J[" l "]" => Fin (l + 1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k + 1) → RingIncrements (l + 1))

set_option maxHeartbeats 7800000 in
theorem exists_norm_crossoverBulkClippedReference_det_ratio_le_positive_defect_energy (k : ℕ)
    {δ : ℝ} (hδ : 0<δ) :
    ∃ d C A : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ A ∧ ∀ {l : ℕ}, 3 ≤ l + 1 →
      ∀ (a : ℂ),δ≤1-‖a‖^2 → ∀ (x : X[k,l]) (T : Finset J[l]) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k])) {r q : ℝ},
      0 ≤ r → r ≤ d → 0 ≤ q → q + Real.pi / (l + 1 : ℝ) ≤ d →
      (∀ i ∉ T, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d/8) →
      let D := crossoverPositiveFrameDefectRows T ∪
        (crossoverWishartRadiusDefectSites r R ∪ crossoverAngularRadiusDefectSites q Y)
      let Q (i : J[l]) := R i-(‖a‖^2:ℝ) • (1:M[k])
      let G₀ := ginibreRingGaugedAugmentedFlat l (k+1) a
      let G' := crossoverAugmentedReplaceRows
        (ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) Q Y a) G₀ D
      ‖G'.det / G₀.det‖ ≤ Real.exp (A * |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)| +
        C * (1 + (D.card : ℝ) +
          ginibreFrameFieldEnergy (crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T) +
          ginibreWishartFieldClippedOperatorEnergy R + (∑ i, ginibreRingAngularGap Y i) +
          ∑ i ∈ T, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
            schurScalarCoercivityConstant))) := by
  obtain ⟨d₀, C₀, A, hd₀, hC₀, hA, hRegular⟩ :=
    exists_norm_ginibreRingGaugedAugmented_clipped_positive_ratio_le_bulkEnergy k hδ
  obtain ⟨d₁, C₁, hd₁, hC₁, hCompare⟩ := exists_crossoverBulkClippedReference_det_ratio_le_repaired_of_superset k hδ
  obtain ⟨d₂, K, hd₂, hK, hCoords⟩ := exists_ginibreRingRepairedAngularCoordinates (k + 1) hd₀
  let b := min d₀ (min d₁ d₂)
  let d := min (b / 8) (1 / 8)
  let C := C₁ + C₀ * (1 + K * (1 + Real.pi^2))
  have hb : 0 < b := lt_min hd₀ (lt_min hd₁ hd₂)
  have hd : 0 < d := lt_min (div_pos hb (by norm_num)) (by norm_num)
  have hdB : d ≤ b / 8 := min_le_left _ _
  have hdEighth : d ≤ 1 / 8 := min_le_right _ _
  have hSmall : d ≤ b := hdB.trans (div_le_self hb.le (by norm_num))
  have hd0 : d ≤ d₀ := hSmall.trans (min_le_left _ _)
  have hd1 : d ≤ d₁ := hSmall.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd2 : d ≤ d₂ := hSmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨d, C, A, hd, by unfold C; positivity, hA, ?_⟩
  intro l hL a ha x T R Y r q hr hrd hq hqd hx D Q G₀ G'
  let η := Real.pi / (l + 1 : ℝ)
  let S := crossoverWishartRadiusClip r R
  let g := crossoverPhysicalFrameClippedBackward x T
  let h := crossoverPhysicalFrameClippedForward x T
  have hd₁' : d ≤ 1 := hdEighth.trans (by norm_num)
  have hg (i : J[l]) : ‖g i-1‖ ≤ d₁ :=
    (crossoverPhysicalFrameClipped_locally_small x T hd.le hd₁' hx i).1.trans hd1
  have hh (i : J[l]) : ‖h i-1‖ ≤ d₁ :=
    (crossoverPhysicalFrameClipped_locally_small x T hd.le hd₁' hx i).2.trans hd1
  have hG' : G' = crossoverAugmentedReplaceRows (ginibreRingGaugedAugmented g h Q Y a) G₀ D := by
    ext i j
    let site := ginibreRingAugmentedSite i
    change (if site∈D then G₀ i j else
      ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) Q Y a i j) =
        if site∈D then G₀ i j else ginibreRingGaugedAugmented g h Q Y a i j
    split_ifs with hi
    · rfl
    · have hPos : site ∉ crossoverPositiveFrameDefectRows T := fun ha => hi (Finset.mem_union_left _ ha)
      exact ginibreRingGaugedAugmented_row_eq_of_nearby_frame_agree _ _ g h Q Y a i j
        (fun b hb => (crossoverPhysicalFrameClipped_agrees_near_retained x T hPos hb).1)
        (fun b hb => (crossoverPhysicalFrameClipped_agrees_near_retained x T hPos hb).2)
  obtain ⟨Z, hZ, hClose, hInv, hRatio⟩ :=
    hCompare a ha g h R Y hr (hrd.trans hd1) hq (hqd.trans hd1) hg hh D (fun _ hi => Finset.mem_union_right _ hi)
  obtain ⟨Ξ, hΞ, hStep, hLog, hAngle⟩ :=
    hCoords Y Z q η (by unfold η; positivity) (hqd.trans hd2) hZ hClose
  have hSize (i) : ‖S i - 1‖ ≤ d₀ := (norm_crossoverWishartRadiusClip_sub_one_le hr R i).trans (hrd.trans hd0)
  let H := ginibreRingGaugedAugmented g h (fun i ↦ S i-(‖a‖^2:ℝ) • (1:M[k])) Z a
  let EFrame := ginibreFrameFieldEnergy (crossoverPositiveClippedCoordinates (ginibreFrameClosedTangentField x) T)
  let ECost := ∑ i ∈ T, (1+crossoverPositiveDefectSiteCost (ginibreFrameClosedTangentField x i)/
    schurScalarCoercivityConstant)
  let ELocal := EFrame+ginibreWishartFieldClippedOperatorEnergy S+(∑ i, ginibreMatrixOperatorNorm (Ξ i)^2)+ECost
  have hRegularRatio : ‖H.det / G₀.det‖ ≤ Real.exp (A * |ginibreWishartFieldCenteredTrace S| + C₀ * ELocal) :=
    hRegular hL a ha x T S Ξ Z hΞ hStep
      (fun i hi => (hx i hi).trans (div_le_div_of_nonneg_right hd0 (by norm_num)))
      (fun i => ⟨hSize i,hLog i⟩)
  have hRatio' : ‖G'.det/H.det‖ ≤ Real.exp (C₁*(1+(D.card:ℝ))) := by
    rw [hG']
    exact hRatio
  let ERadial := ginibreWishartFieldClippedOperatorEnergy R
  let EAngle := ∑ i, ginibreRingAngularGap Y i
  have hFrame : 0 ≤ EFrame := ginibreFrameFieldEnergy_nonneg _
  have hECost : 0 ≤ ECost := Finset.sum_nonneg (fun _ _ => add_nonneg zero_le_one
    (div_nonneg (crossoverPositiveDefectSiteCost_nonneg _) schurScalarCoercivityConstant_pos.le))
  have hRadial : 0 ≤ ERadial := ginibreWishartFieldClippedOperatorEnergy_nonneg _
  have hNonnegAngle : 0 ≤ EAngle := Finset.sum_nonneg fun i _ => (ginibreRingAngularGap_range Y i).1
  have hEta : (l + 1 : ℝ) * η^2 ≤ Real.pi^2 := by
    have hLen : (1 : ℝ) ≤ l + 1 := le_add_of_nonneg_left (Nat.cast_nonneg l)
    unfold η
    rw [div_pow, ← mul_div_assoc, pow_two (l + 1 : ℝ)]
    calc
      _ = Real.pi^2 / (l + 1 : ℝ) := by field_simp
      _ ≤ _ := div_le_self (sq_nonneg _) hLen
  have hTotal : ELocal ≤ EFrame + ERadial + K * (EAngle + Real.pi^2)+ECost :=
    add_le_add_left (add_le_add
      (add_le_add le_rfl (ginibreWishartFieldClippedOperatorEnergy_radialClip_le r R))
      (hAngle.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hEta) hK.le))) _
  have hProduct : ‖G'.det / G₀.det‖ = ‖G'.det / H.det‖ * ‖H.det / G₀.det‖ := by
    rw [← norm_mul, div_mul_div_comm, mul_comm H.det G₀.det, mul_div_mul_right _ _ (show H.det ≠ 0 from hInv.ne_zero)]
  rw [hProduct]
  refine (mul_le_mul hRatio' hRegularRatio (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change C₁ * (1 + (D.card : ℝ)) +
      (A * |ginibreWishartFieldCenteredTrace S| + C₀ * ELocal) ≤
    A * |ginibreWishartFieldCenteredTrace S| + C * (1 + (D.card : ℝ) + EFrame + ERadial + EAngle + ECost)
  have hc1 : C₁ * (1 + (D.card : ℝ)) ≤ C₁ * (1 + (D.card : ℝ) + EFrame + ERadial + EAngle + ECost) := by
    exact mul_le_mul_of_nonneg_left (by linarith only [hFrame, hRadial, hNonnegAngle,hECost]) hC₁.le
  have hc2 : EFrame + ERadial + K * (EAngle + Real.pi^2) + ECost ≤
      (1 + K * (1 + Real.pi^2)) * (1 + (D.card : ℝ) + EFrame + ERadial + EAngle + ECost) := by
    let B := 1 + (D.card : ℝ) + EFrame + ERadial + EAngle + ECost
    have hOne : 1 ≤ B := by unfold B; linarith only [hFrame, hRadial, hNonnegAngle,hECost, Nat.cast_nonneg (α := ℝ) D.card]
    have hB₁ : EFrame + ERadial + ECost ≤ B := by unfold B; linarith only [hNonnegAngle, Nat.cast_nonneg (α := ℝ) D.card]
    have hB₂ : EAngle ≤ B := by unfold B; linarith only [hFrame, hRadial,hECost, Nat.cast_nonneg (α := ℝ) D.card]
    have hB₃ := mul_le_mul_of_nonneg_left hOne (sq_nonneg Real.pi)
    have hB₄ := mul_le_mul_of_nonneg_left (add_le_add hB₂ hB₃) hK.le
    calc
      _ = EFrame + ERadial + ECost + K * (EAngle + Real.pi^2) := by ring
      _ ≤ B + K * (B + Real.pi^2 * B) := add_le_add hB₁ (by simpa only [mul_one] using hB₄)
      _ = _ := by change _ = (1 + K * (1 + Real.pi^2)) * B; ring
  have h := mul_le_mul_of_nonneg_left (hTotal.trans hc2) hC₀.le
  unfold C
  rw [add_mul, mul_assoc C₀]
  exact (add_le_add hc1 (add_le_add le_rfl h)).trans_eq (by ring)

end NHBandPoisson
