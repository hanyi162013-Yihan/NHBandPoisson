module

public import NHBandPoisson.CrossoverExtensivePhysicalEnvelope
public import NHBandPoisson.CrossoverPhysicalClippedReferenceComparison
public import NHBandPoisson.CrossoverRepairedAngularEnergy
public import NHBandPoisson.CrossoverWishartClippedRadialMoments

/-! The clipped reference determinant at the spectral origin has an
extensive energy bound with a constant charge at each replaced site. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "F[" k "]" => Fin (k + 1)
local notation "J[" l "]" => Fin (l + 1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k + 1) → RingIncrements (l + 1))

set_option maxHeartbeats 7800000 in
theorem exists_norm_crossoverClippedReference_det_ratio_le_energy (k : ℕ) :
    ∃ d C A : ℝ, 0 < d ∧ 0 < C ∧ 0 ≤ A ∧ ∀ {l : ℕ}, 3 ≤ l + 1 →
      ∀ (x : X[k,l]) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k])) {r q : ℝ},
      0 ≤ r → r ≤ d → 0 ≤ q → q + Real.pi / (l + 1 : ℝ) ≤ d →
      (∀ i, (R i).IsHermitian) →
      (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d) →
      let D := crossoverWishartRadiusDefectSites r R ∪ crossoverAngularRadiusDefectSites q Y
      let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) 0
      let G' := crossoverAugmentedReplaceRows
        (ginibreRingGaugedAugmented (ginibrePhysicalFrameBackward x) (ginibrePhysicalFrameForward x) R Y 0) G₀ D
      ‖G'.det / G₀.det‖ ≤ Real.exp (A * |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)| +
        C * (1 + (D.card : ℝ) + ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x) +
          ginibreWishartFieldClippedOperatorEnergy R + ∑ i, ginibreRingAngularGap Y i)) := by
  obtain ⟨d₀, C₀, A, hd₀, hC₀, hA, hRegular⟩ :=
    exists_norm_ginibreRingGaugedAugmented_ratio_le_energy (show (0 : ℝ) < 1 by norm_num) k
  obtain ⟨d₁, C₁, hd₁, hC₁, hCompare⟩ := exists_crossoverClippedReference_det_ratio_le_repaired k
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
  intro l hL x R Y r q hr hrd hq hqd hR hx D G₀ G'
  let η := Real.pi / (l + 1 : ℝ)
  let S := crossoverWishartRadiusClip r R
  let g := ginibrePhysicalFrameBackward x
  let h := ginibrePhysicalFrameForward x
  have hHeight (i : J[l]) := ginibreRingClosedFrame_local_size x (fun j => (hx j).trans hdEighth) i
  have hg (i : J[l]) : ‖g i - 1‖ ≤ d₁ := by
    refine (hHeight i).1.trans ?_
    have hs := hx ((finRotate (l + 1)).symm i)
    have hb1 : b ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hs, hdB, hb1]
  have hh (i : J[l]) : ‖h i - 1‖ ≤ d₁ := by
    refine (hHeight i).2.trans ?_
    have hs := hx i
    have hb1 : b ≤ d₁ := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [hs, hdB, hb1, hd]
  obtain ⟨Z, hZ, hClose, hInv, hRatio⟩ :=
    hCompare g h R Y hr (hrd.trans hd1) hq (hqd.trans hd1) hg hh
  obtain ⟨Ξ, hΞ, hStep, hLog, hAngle⟩ :=
    hCoords Y Z q η (by unfold η; positivity) (hqd.trans hd2) hZ hClose
  have hS (i) : (S i).IsHermitian := by
    unfold S crossoverWishartRadiusClip
    split_ifs
    · exact Matrix.isHermitian_one
    · exact hR i
  have hSize (i) : ‖S i - 1‖ ≤ d₀ := (norm_crossoverWishartRadiusClip_sub_one_le hr R i).trans (hrd.trans hd0)
  let H := ginibreRingGaugedAugmented g h S Z 0
  have hRegularRatio : ‖H.det / G₀.det‖ ≤ Real.exp
      (A * |ginibreWishartFieldCenteredTrace S| + C₀ * ginibreRingClosedScalarClippedEnergy x S Ξ 0) := by
    simpa [H, g, h, G₀, ginibreRingRadialShift] using
      hRegular hL (0 : ℂ) (by norm_num) (fun _ => (0 : ℂ)) (by simp) 0 le_rfl hd₀.le (by simp)
        x S Ξ Z hS hΞ hStep fun i => ⟨(hx i).trans hd0, hSize i, hLog i⟩
  let EFrame := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x)
  let ERadial := ginibreWishartFieldClippedOperatorEnergy R
  let EAngle := ∑ i, ginibreRingAngularGap Y i
  have hFrame : 0 ≤ EFrame := ginibreFrameFieldEnergy_nonneg _
  have hRadial : 0 ≤ ERadial := ginibreWishartFieldClippedOperatorEnergy_nonneg _
  have hNonnegAngle : 0 ≤ EAngle := Finset.sum_nonneg fun i _ => (ginibreRingAngularGap_range Y i).1
  have hEta : (l + 1 : ℝ) * η^2 ≤ Real.pi^2 := by
    have hLen : (1 : ℝ) ≤ l + 1 := le_add_of_nonneg_left (Nat.cast_nonneg l)
    unfold η
    rw [div_pow, ← mul_div_assoc, pow_two (l + 1 : ℝ)]
    calc
      _ = Real.pi^2 / (l + 1 : ℝ) := by field_simp
      _ ≤ _ := div_le_self (sq_nonneg _) hLen
  have hTotal : ginibreRingClosedScalarClippedEnergy x S Ξ 0 ≤ EFrame + ERadial + K * (EAngle + Real.pi^2) := by
    unfold ginibreRingClosedScalarClippedEnergy
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero]
    exact add_le_add
      (add_le_add le_rfl (ginibreWishartFieldClippedOperatorEnergy_radialClip_le r R))
      (hAngle.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hEta) hK.le))
  have hProduct : ‖G'.det / G₀.det‖ = ‖G'.det / H.det‖ * ‖H.det / G₀.det‖ := by
    rw [← norm_mul, div_mul_div_comm, mul_comm H.det G₀.det, mul_div_mul_right _ _ (show H.det ≠ 0 from hInv.ne_zero)]
  rw [hProduct]
  refine (mul_le_mul hRatio hRegularRatio (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change C₁ * (1 + (D.card : ℝ)) +
      (A * |ginibreWishartFieldCenteredTrace S| + C₀ * ginibreRingClosedScalarClippedEnergy x S Ξ 0) ≤
    A * |ginibreWishartFieldCenteredTrace S| + C * (1 + (D.card : ℝ) + EFrame + ERadial + EAngle)
  have hc1 : C₁ * (1 + (D.card : ℝ)) ≤ C₁ * (1 + (D.card : ℝ) + EFrame + ERadial + EAngle) := by
    exact mul_le_mul_of_nonneg_left (by linarith only [hFrame, hRadial, hNonnegAngle]) hC₁.le
  have hc2 : EFrame + ERadial + K * (EAngle + Real.pi^2) ≤
      (1 + K * (1 + Real.pi^2)) * (1 + (D.card : ℝ) + EFrame + ERadial + EAngle) := by
    let B := 1 + (D.card : ℝ) + EFrame + ERadial + EAngle
    have hOne : 1 ≤ B := by unfold B; linarith only [hFrame, hRadial, hNonnegAngle, Nat.cast_nonneg (α := ℝ) D.card]
    have hB₁ : EFrame + ERadial ≤ B := by unfold B; linarith only [hNonnegAngle, Nat.cast_nonneg (α := ℝ) D.card]
    have hB₂ : EAngle ≤ B := by unfold B; linarith only [hFrame, hRadial, Nat.cast_nonneg (α := ℝ) D.card]
    have hB₃ := mul_le_mul_of_nonneg_left hOne (sq_nonneg Real.pi)
    have hB₄ := mul_le_mul_of_nonneg_left (add_le_add hB₂ hB₃) hK.le
    calc
      _ ≤ B + K * (B + Real.pi^2 * B) := add_le_add hB₁ (by simpa using hB₄)
      _ = _ := by change _ = (1 + K * (1 + Real.pi^2)) * B; ring
  have h := mul_le_mul_of_nonneg_left (hTotal.trans hc2) hC₀.le
  unfold C
  rw [add_mul, mul_assoc C₀]
  exact (add_le_add hc1 (add_le_add le_rfl h)).trans_eq (by ring)

end NHBandPoisson
