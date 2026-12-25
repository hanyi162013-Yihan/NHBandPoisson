module

public import NHBandPoisson.CrossoverPhysicalClippedReferenceEnvelope
public import NHBandPoisson.CrossoverPhysicalSpatialJointDefectBound

/-! At the origin the full special determinant is controlled by
the frame, angular, and radial energies and explicit defect weights. -/

@[expose] public noncomputable section

open Matrix
open scoped BigOperators Matrix.Norms.L2Operator

namespace NHBandPoisson

local notation "J[" l "]" => Fin (l + 1)
local notation "F[" k "]" => Fin (k + 1)
local notation "M[" k "]" => Matrix (F[k]) (F[k]) ℂ
local notation "P[" k "]" => F[k] × F[k]
local notation "X[" k "," l "]" => (GinibreHermitianComponent (k + 1) → RingIncrements (l + 1))

private theorem exp_card_union_mul_prod_le {J : Type*} [DecidableEq J] (S T : Finset J)
    {p : ℕ} (hp : 0 < p) (u : J → ℝ) {v C : ℝ} (hu : ∀ i, 0 ≤ u i) (hv : 0 ≤ v) (hC : 0 ≤ C) :
    Real.exp (C * ((S ∪ T).card : ℝ)) * ((∏ i ∈ S, (u i)^p) * (v^p)^T.card) ≤
      (∏ i ∈ S, (Real.exp (C / p) * u i)^p) * ((Real.exp (C / p) * v)^p)^T.card := by
  let e := Real.exp (C / p)
  have hp' : (p : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hp)
  have he : e^p = Real.exp C := by
    rw [show e = Real.exp (C / p) from rfl, ← Real.exp_nat_mul]
    congr 1
    field_simp
  have hCards : ((S ∪ T).card : ℝ) ≤ (S.card : ℝ) + T.card := by
    exact_mod_cast Finset.card_union_le S T
  have hProd : 0 ≤ (∏ i ∈ S, (u i)^p) * (v^p)^T.card :=
    mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (hu i) _) (by positivity)
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hCards hC)) hProd).trans_eq ?_
  simp only [mul_pow, show Real.exp (C / (p : ℝ)) ^ p = Real.exp C from he,
    Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_nat_mul]
  rw [mul_add, Real.exp_add]
  ring

set_option maxHeartbeats 6400000 in
theorem exists_norm_ginibreRingSpatialSpecialRadialFactor_le_energy_with_defects_at_zero (k : ℕ)
    {β τ θ : ℝ} (hβ : 0 ≤ β) (hτ : 0 ≤ τ) (hθ : 0 < θ) :
    ∃ b : ℕ, 0 < b ∧ ∃ d K B₀ C A : ℝ, 0 < d ∧ 0 ≤ K ∧ 1 ≤ B₀ ∧ 0 < C ∧ 0 ≤ A ∧
    ∀ {l : ℕ}, 3 ≤ l + 1 → b ≤ l + 1 → ∀ (x : X[k,l]), x ∈ ginibreFrameClippingBox β →
    ∀ (z : F[k] → ℂ) (R : J[l] → M[k]) (Y : J[l] → ComplexUnitary (F[k]))
      (B D : M[k]) (a : J[l] → ℂ) (ε r q : ℝ),
    Matrix.diagonal z = (ε : ℂ) • D → 0 ≤ r → r ≤ d → 0 ≤ q → q + Real.pi / (l + 1 : ℝ) ≤ d →
    (∀ i, (R i).IsHermitian) →
    (∀ i, ginibreFrameCoordinateSize (ginibreFrameClosedTangentField x i) ≤ d) →
    ∀ (U : Matrix (J[l] × F[k]) (Fin ((k + 1) * l)) ℂ), Uᴴ * U = 1 →
    let V := ginibreRingFrameNormalScale l • ginibreRingAmplitudeFrameFromHeights (ginibreFramePhysicalPrefix x)
    U * Uᴴ + V * Vᴴ = 1 →
    let S := crossoverWishartRadiusDefectSites r R
    let T := crossoverAngularRadiusDefectSites q Y
    let Δ := (ginibreTangentFourierDeterminant l 0 : ℂ) ^ Fintype.card (P[k])
    let j := ginibreGreedyIntervalCount (ginibreFrameTangentIntervalTransferLog x) τ
    let M₁ := ginibreRingSpatialResidualBySite V B D a ε
    let H := B₀ * (1 + (l + 1 : ℝ)) ^ 2
    let E := ginibreFrameFieldEnergy (ginibreFrameClosedTangentField x) +
      ginibreWishartFieldClippedOperatorEnergy R + ∑ i, ginibreRingAngularGap Y i
    ‖ginibreRingSpatialSpecialRadialFactor z (fun i => (ε : ℂ) • (B - a i • 1)) a ε V U R Y / Δ‖ ≤
      ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖ *
        Real.exp (K * (1 + (j : ℝ)) + θ * ((l + 1 : ℝ) * ginibreComplexFrobeniusSq M₁) +
          A * |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)| + C * (1 + E)) *
        ((∏ i ∈ S, (H * (1 + ‖R i‖)) ^ Fintype.card (P[k] ⊕ P[k])) *
          ((H * (2 + r)) ^ Fintype.card (P[k] ⊕ P[k])) ^ T.card) := by
  obtain ⟨d₁, C, A, hd₁, hC, hA, hRef⟩ := exists_norm_crossoverClippedReference_det_ratio_le_energy k
  obtain ⟨b, hb, d₀, K, B₀, hd₀, hK, hB₀, hSpec⟩ :=
    exists_norm_ginibreRingSpatialSpecialRadialFactor_le_with_joint_defects_of_radii_at_zero k hβ hτ hθ
  let d := min d₁ (min (d₀ / 8) (1 / 8))
  let p := Fintype.card (P[k] ⊕ P[k])
  let e := Real.exp (C / p)
  have hp : 0 < p := Fintype.card_pos
  have he : 1 ≤ e := Real.one_le_exp (div_nonneg hC.le (Nat.cast_nonneg p))
  have hd : 0 < d := lt_min hd₁ (lt_min (div_pos hd₀ (by norm_num)) (by norm_num))
  have hd8 : d ≤ d₀ / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hd1 : d ≤ d₁ := min_le_left _ _
  refine ⟨b, hb, d, K, e * B₀, C, A, hd, hK, one_le_mul_of_one_le_of_one_le he hB₀, hC, hA, ?_⟩
  intro l hL hbL x hx z R Y B D a ε r q hz hr hrd hq hqd hR hxSmall U hU V hV S T Δ j M₁ H E
  let g := ginibrePhysicalFrameBackward x
  let h := ginibrePhysicalFrameForward x
  have hs (i : J[l]) := ginibreRingClosedFrame_local_size x
    (fun j => (hxSmall j).trans ((min_le_right _ _).trans (min_le_right _ _))) i
  have hg (i : J[l]) : ‖g i - 1‖ ≤ d₀ := (hs i).1.trans (by
    have hi := hxSmall ((finRotate (l + 1)).symm i)
    linarith only [hi, hd8])
  have hh (i : J[l]) : ‖h i - 1‖ ≤ d₀ := (hs i).2.trans (by
    have hi := hxSmall i
    linarith only [hi, hd8, hd])
  have hqd₀ : q ≤ d₀ / 2 := by
    have hpN : 0 ≤ Real.pi / (l + 1 : ℝ) := by positivity
    linarith only [hqd, hpN, hd8, hd₀]
  have hr₀ : r ≤ d₀ := by linarith only [hrd, hd8, hd₀]
  have hSpecial := hSpec hL hbL x hx z R Y B D a ε r q hz hr hr₀ hq hqd₀ hg hh U hU hV
  have hReference := hRef hL x R Y hr (hrd.trans hd1) hq (hqd.trans hd1) hR (fun i => (hxSmall i).trans hd1)
  let Q := ‖(ginibreFramePhysicalJacobian x) ^ (k + 1)‖
  let u := K * (1 + (j : ℝ)) + θ * ((l + 1 : ℝ) * ginibreComplexFrobeniusSq M₁)
  let v := A * |ginibreWishartFieldCenteredTrace (crossoverWishartRadiusClip r R)|
  let W₀ := B₀ * (1 + (l + 1 : ℝ)) ^ 2
  let f (i : J[l]) := W₀ * (1 + ‖R i‖)
  let w := W₀ * (2 + r)
  let P₀ := (∏ i ∈ S, (f i)^p) * (w^p)^T.card
  have hP₀ : 0 ≤ P₀ := by
    have hW₀ : 0 ≤ W₀ := mul_nonneg (zero_le_one.trans hB₀) (sq_nonneg _)
    exact mul_nonneg (Finset.prod_nonneg fun i _ => pow_nonneg (mul_nonneg hW₀ (by positivity)) _)
      (pow_nonneg (pow_nonneg (mul_nonneg hW₀ (by positivity)) _) _)
  let G₀ := ginibreRingGaugedAugmentedFlat l (k + 1) 0
  let G' := crossoverAugmentedReplaceRows (ginibreRingGaugedAugmented g h R Y 0) G₀ (S ∪ T)
  have hS' : ‖ginibreRingSpatialSpecialRadialFactor z (fun i => (ε : ℂ) • (B - a i • 1)) a ε V U R Y / Δ‖ ≤
      Q * ‖G'.det / G₀.det‖ * Real.exp u * P₀ := hSpecial
  have hR' : ‖G'.det / G₀.det‖ ≤ Real.exp (v + C * (1 + ((S ∪ T).card : ℝ) + E)) :=
    hReference.trans_eq (by congr 1; simp only [E]; ring)
  have hD := exp_card_union_mul_prod_le S T hp f (v := w) (C := C)
    (fun i => mul_nonneg (mul_nonneg (zero_le_one.trans hB₀) (sq_nonneg _)) (by positivity))
    (mul_nonneg (mul_nonneg (zero_le_one.trans hB₀) (sq_nonneg _)) (by positivity)) hC.le
  have hH : H = e * W₀ := by simp only [H, W₀, mul_assoc]
  calc
    _ ≤ Q * Real.exp (v + C * (1 + ((S ∪ T).card : ℝ) + E)) * Real.exp u * P₀ :=
      hS'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR' (norm_nonneg _)) (Real.exp_nonneg _)) hP₀)
    _ = Q * Real.exp (u + v + C * (1 + E)) * (Real.exp (C * ((S ∪ T).card : ℝ)) * P₀) := by
      rw [show v + C * (1 + ((S ∪ T).card : ℝ) + E) =
        (v + C * (1 + E)) + C * ((S ∪ T).card : ℝ) by ring,
        Real.exp_add (v + C * (1 + E)) (C * ((S ∪ T).card : ℝ)),
        show u + v + C * (1 + E) = (v + C * (1 + E)) + u by ring,
        Real.exp_add (v + C * (1 + E)) u]
      ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
      rw [hH]
      simpa only [P₀, f, w, e, mul_assoc] using hD

end NHBandPoisson
