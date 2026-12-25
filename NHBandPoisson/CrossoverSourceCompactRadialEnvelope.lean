module

public import NHBandPoisson.CrossoverSourceCompactRadialExponentLimit
public import NHBandPoisson.GinibreMicroscopicSourceScale
public import NHBandPoisson.GinibreGeometricMemoryMoments

/-! The untruncated traceless translated radial exponent is dominated
by one plus the sum of squared physical logarithms on the closed chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

local notation "G" => ComplexUnitary (Fin k)

set_option maxHeartbeats 6500000 in
theorem exists_norm_crossoverSourceCompactRadialExponent_le_anchored_uniform
    (hk : 0 < k) {A B V : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : 0 ≤ V) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (d : Fin k → ℂ), ‖d‖ ≤ V → (Matrix.diagonal d).trace = 0 → ∀ (u₀ : G) (l : ℕ), 3 ≤ l + 1 →
      ∀ (a : ℂ), ‖a‖ ≤ A →
      ∀ (ξ : Fin (l + 1) → M), ∀ hHerm : ∀ i, (ξ i).IsHermitian,
      (∀ i, ginibreMatrixOperatorNorm (ξ i) ≤ δ) →
      let γ i := ginibreHermitianExponential (ξ i) (hHerm i)
      ginibreOrderedFinProduct γ = 1 →
      ∀ W : ℝ, 0 < W → (k : ℝ) ≤ W →
      let ε := (Real.sqrt (W * (l + 1 : ℝ)))⁻¹
      W * ε ≤ B →
      let U (i : Fin (l + 1)) := u₀ * ginibreGroupIntervalProduct γ 0 i.val
      let X := ((W - k : ℝ) : ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ a + (ε : ℂ) * d v) U i).trace -
          (ginibreRingRadialShift (fun _ ↦ a) U i).trace)
      ‖X‖ ≤ C * (1 + ∑ i, (ginibreMatrixOperatorNorm (ξ i))^2) := by
  obtain ⟨δ₁, D₁, hδ₁, hD₁, hBound⟩ :=
    exists_norm_ginibreMicroscopicSource_remainder_le_uniform (k := k) hk hA hV
  obtain ⟨δ₂, hδ₂, hUnit⟩ :=
    exists_norm_crossoverSourceCompact_angularInverse_orbital_sub_le_anchored (0 : M) (by norm_num : 0 < (1 : ℝ))
  let δ := min 1 (min δ₁ δ₂)
  let D₀ := (k : ℝ)^4 * V^2
  let C := D₁ * B + D₁ + D₀ + 1
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hδ₁ hδ₂)
  have hC : 0 < C := by unfold C D₀; positivity
  refine ⟨δ,C,hδ,hC,?_⟩
  intro d hd hD u₀ l hl a ha ξ hHerm hSmall γ hClosed W hW hRank ε hScale U X
  let D := Matrix.diagonal d
  have hNorm : ‖D‖ ≤ V := by simpa only [D,Matrix.norm_diagonal] using hd
  have hStep (i : Fin (l + 1)) :
      U (finRotate (l + 1) i) = U i * ginibreHermitianExponential (ξ i) (hHerm i) := by
    unfold U
    have h := crossoverSourceCompact_cyclicPrefix_step γ hClosed i
    change ginibreGroupIntervalProduct γ 0 (finRotate (l+1) i).val =
      ginibreGroupIntervalProduct γ 0 i.val * γ i at h
    rw [h,mul_assoc]
  have hSmall₁ (i : Fin (l + 1)) : ginibreMatrixOperatorNorm (ξ i) ≤ δ₁ :=
    (hSmall i).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hSmall₂ (i : Fin (l + 1)) : ‖ξ i‖ ≤ δ₂ :=
    (norm_le_ginibreMatrixOperatorNorm _).trans
      ((hSmall i).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let Γ i := ginibreRingRadialAngularFactor U i
  have hΓ (i : Fin (l + 1)) : IsUnit (Γ i).det := (hUnit u₀ l hl ξ hHerm hSmall₂ hClosed).1 i
  have hScalar (i : Fin (l + 1)) :
      (ginibreRingRadialShift (fun _ ↦ a) U i).trace = (‖a‖^2 : ℝ) • ((Γ i)⁻¹).trace := by
    simpa [Γ] using trace_ginibreRingRadialShift_microscopic a 0 d U i (hΓ i)
  let S := ∑ i, ((ginibreRingRadialShift (fun v ↦ a + (ε : ℂ) * d v) U i).trace -
    (ginibreRingRadialShift (fun _ ↦ a) U i).trace)
  let O := (l + 1 : ℂ)⁻¹ * ∑ i, (ginibreConjugatedSource D (U i) * Dᴴ).trace
  let R := ∑ i, (ginibreMatrixOperatorNorm (ξ i))^2
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hAvg : (l + 1 : ℝ)⁻¹ * ∑ i, ginibreMatrixOperatorNorm (ξ i) ≤ 1 := by
    have hS : (∑ i, ginibreMatrixOperatorNorm (ξ i)) ≤ (l + 1 : ℝ) := by
      refine (Finset.sum_le_sum (fun i _ ↦ (hSmall i).trans (min_le_left _ _))).trans_eq ?_
      simp
    rw [mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hS)
  have hO : ‖O‖ ≤ D₀ := by
    have hPoint (i : Fin (l + 1)) : ‖(ginibreConjugatedSource D (U i) * Dᴴ).trace‖ ≤ D₀ := by
      refine (norm_trace_le_card_mul_entrywise_norm _).trans ?_
      refine (mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le _ _) (Nat.cast_nonneg _)).trans ?_
      rw [Matrix.norm_conjTranspose]
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (norm_ginibreConjugatedSource_le D (U i))
        (Nat.cast_nonneg k)) (norm_nonneg D)
      refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)).trans ?_
      have hN := pow_le_pow_left₀ (norm_nonneg D) hNorm 2
      unfold D₀
      nlinarith only [mul_le_mul_of_nonneg_left hN (show 0≤(k:ℝ)^4 by positivity)]
    unfold O
    rw [mul_comm, ← div_eq_mul_inv, norm_div, show (l + 1 : ℂ) = ((l+1:ℕ):ℂ) by simp,
      Complex.norm_natCast]
    refine (div_le_iff₀ (by positivity)).mpr ((norm_sum_le _ _).trans ((Finset.sum_le_sum
      (fun i _ ↦ hPoint i)).trans_eq ?_))
    simp [nsmul_eq_mul, mul_comm, Nat.cast_add]
  have hRemainder : ‖(W : ℂ) * S - O‖ ≤ D₁ * ((W*ε)*R) + D₁ * ((l + 1 : ℝ)⁻¹ *
      ∑ i, ginibreMatrixOperatorNorm (ξ i)) := by
    have h := hBound a d ha hd l hl U ξ hHerm hSmall₁ hStep W hW
    simpa only [S, O, R, Γ, D, hScalar, hD, star_zero, mul_zero, add_zero, sub_zero] using h
  have hScaled : ‖(W : ℂ) * S‖ ≤ (D₁*B) * R + D₁ + D₀ := by
    rw [← sub_add_cancel ((W : ℂ) * S) O]
    refine (norm_add_le _ _).trans ((add_le_add hRemainder hO).trans ?_)
    have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hScale hR) hD₁.le
    have h₂ := mul_le_mul_of_nonneg_left hAvg hD₁.le
    linarith only [h₁, h₂]
  have hX : X = ((1 - (k : ℝ)/W : ℝ) : ℂ) * ((W : ℂ) * S) := by
    change ((W - (k : ℝ) : ℝ) : ℂ) * S = ((1 - (k : ℝ)/W : ℝ) : ℂ) * ((W : ℂ) * S)
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have hκ : 0 ≤ 1 - (k : ℝ) / W ∧ 1 - (k : ℝ) / W ≤ 1 :=
    ⟨sub_nonneg.mpr ((div_le_iff₀ hW).mpr (by simpa only [one_mul] using hRank)),
      sub_le_self _ (div_nonneg (Nat.cast_nonneg _) hW.le)⟩
  rw [hX, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ.1]
  refine ((mul_le_mul_of_nonneg_right hκ.2 (norm_nonneg _)).trans_eq (one_mul _)).trans (hScaled.trans ?_)
  have hD₀ : 0 ≤ D₀ := by unfold D₀; positivity
  have hMajor : 0 ≤ (D₁ + D₀ + 1) * R := by positivity
  unfold C
  nlinarith only [hMajor, mul_nonneg hD₁.le hB]

set_option maxHeartbeats 6500000 in
theorem exists_norm_crossoverSourceCompactRadialExponent_le_anchored
    (hk : 0 < k) (d : Fin k → ℂ) (hD : (Matrix.diagonal d).trace = 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (u₀ : G) (l : ℕ), 3 ≤ l + 1 →
      ∀ (a : ℂ), ‖a‖ ≤ A →
      ∀ (ξ : Fin (l + 1) → M), ∀ hHerm : ∀ i, (ξ i).IsHermitian,
      (∀ i, ginibreMatrixOperatorNorm (ξ i) ≤ δ) →
      let γ i := ginibreHermitianExponential (ξ i) (hHerm i)
      ginibreOrderedFinProduct γ = 1 →
      ∀ W : ℝ, 0 < W → (k : ℝ) ≤ W →
      let ε := (Real.sqrt (W * (l + 1 : ℝ)))⁻¹
      W * ε ≤ B →
      let U (i : Fin (l + 1)) := u₀ * ginibreGroupIntervalProduct γ 0 i.val
      let X := ((W - k : ℝ) : ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ a + (ε : ℂ) * d v) U i).trace -
          (ginibreRingRadialShift (fun _ ↦ a) U i).trace)
      ‖X‖ ≤ C * (1 + ∑ i, (ginibreMatrixOperatorNorm (ξ i))^2) := by
  obtain ⟨δ,C,hδ,hC,h⟩ :=
    exists_norm_crossoverSourceCompactRadialExponent_le_anchored_uniform hk hA hB (norm_nonneg d)
  exact ⟨δ,C,hδ,hC,h d le_rfl hD⟩

set_option maxHeartbeats 6500000 in
theorem exists_norm_crossoverSourceCompactRadialExponent_le
    (hk : 0 < k) (d : Fin k → ℂ) (hD : (Matrix.diagonal d).trace = 0)
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (l : ℕ), 3 ≤ l + 1 →
      ∀ (a : ℂ), ‖a‖ ≤ A →
      ∀ (ξ : Fin (l + 1) → M), ∀ hHerm : ∀ i, (ξ i).IsHermitian,
      (∀ i, ginibreMatrixOperatorNorm (ξ i) ≤ δ) →
      let γ i := ginibreHermitianExponential (ξ i) (hHerm i)
      ginibreOrderedFinProduct γ = 1 →
      ∀ W : ℝ, 0 < W → (k : ℝ) ≤ W →
      let ε := (Real.sqrt (W * (l + 1 : ℝ)))⁻¹
      W * ε ≤ B →
      let U (i : Fin (l + 1)) := ginibreGroupIntervalProduct γ 0 i.val
      let X := ((W - k : ℝ) : ℂ) * ∑ i,
        ((ginibreRingRadialShift (fun v ↦ a + (ε : ℂ) * d v) U i).trace -
          (ginibreRingRadialShift (fun _ ↦ a) U i).trace)
      ‖X‖ ≤ C * (1 + ∑ i, (ginibreMatrixOperatorNorm (ξ i))^2) := by
  obtain ⟨δ,C,hδ,hC,h⟩ := exists_norm_crossoverSourceCompactRadialExponent_le_anchored hk d hD hA hB
  exact ⟨δ,C,hδ,hC,by simpa only [one_mul] using h (1:G)⟩

end NHBandPoisson
