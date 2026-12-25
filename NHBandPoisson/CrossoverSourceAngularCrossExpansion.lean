module

public import NHBandPoisson.CrossoverSourceAngularInverseTaylor

/-! At a nonzero center the exact Wishart prefactor separates into a
scalar term and a microscopic source term. For trace-zero offsets the
linear inverse coefficient telescopes on the ring. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "U" => ComplexUnitary (Fin k)

theorem ginibreRingRadialReplacementPrefactor_split_source {l : ℕ}
    (W : ℝ) (n : ℕ) (z z₀ : Fin k → ℂ) (Y : Fin (l + 1) → U) :
    ginibreRingRadialReplacementPrefactor W n z Y =
      ginibreRingRadialReplacementPrefactor W n z₀ Y *
        Complex.exp ((W : ℂ) * ∑ i,
          ((ginibreRingRadialShift z Y i).trace - (ginibreRingRadialShift z₀ Y i).trace)) := by
  unfold ginibreRingRadialReplacementPrefactor
  rw [Finset.mul_sum, Complex.exp_sum, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  ring

set_option maxHeartbeats 1900000 in
theorem exists_norm_crossoverSource_angularTrace_sub_quadratic_le (hk : 0 < k) :
    ∃ δ > 0, ∃ C > 0, ∀ {l : ℕ}, 3 ≤ l + 1 →
      ∀ (a : ℂ) (ε : ℝ) (d : Fin k → ℂ), (Matrix.diagonal d).trace = 0 →
      ∀ (Y : Fin (l + 1) → U) (y : Fin (l + 1) → M),
      ∀ hYh : ∀ i, (y i).IsHermitian,
      (∀ i, Y (finRotate (l + 1) i) = Y i * ginibreHermitianExponential (y i) (hYh i)) →
      ∀ r : Fin (l + 1) → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ δ) →
      (∀ i, ginibreMatrixOperatorNorm (y ((finRotate (l + 1)).symm i)) ≤ r i ∧
        ginibreMatrixOperatorNorm (y i) ≤ r i) →
      let D := Matrix.diagonal d
      let p := (finRotate (l + 1)).symm
      let Q (i : Fin (l + 1)) := crossoverSourceAngularInverseQuadratic (y (p i)) (y i)
      let Γ (i : Fin (l + 1)) := ginibreRingRadialAngularFactor Y i
      ‖(∑ i, ((ginibreRingRadialShift (fun j ↦ a + (ε : ℂ) * d j) Y i).trace -
          (ginibreRingRadialShift (fun _ ↦ a) Y i).trace)) -
        (ε : ℂ) * (∑ i, (ginibreMicroscopicLinearSource a D (Y i) * Q i).trace) -
        (ε : ℂ)^2 * (∑ i, (ginibreConjugatedSource D (Y i) * (Γ i)⁻¹ * Dᴴ).trace)‖ ≤
      C * ‖a‖ * ‖D‖ * |ε| * ∑ i, (r i)^3 := by
  obtain ⟨δ, hδ, K, hK, hInverse⟩ := exists_norm_crossoverSourceAngularInverse_sub_quadratic_le hk
  let C := (k : ℝ)^2 * ((k : ℝ)^2 + 1) * K
  refine ⟨δ, hδ, C, by unfold C; positivity, ?_⟩
  intro l hL a ε d hD Y y hYh hY r hr hSize D p Q Γ
  let A (i : Fin (l + 1)) := ginibreAngularDevLinear (y (p i)) (y i)
  let B (i : Fin (l + 1)) := ginibreMicroscopicLinearSource a D (Y i)
  let Z (i : Fin (l + 1)) := ginibreConjugatedSource D (Y i)
  let E (i : Fin (l + 1)) := (Γ i)⁻¹ - 1 + A i - Q i
  have hInv (i : Fin (l + 1)) : IsUnit (Γ i).det ∧ ‖E i‖ ≤ K * (r i)^3 := by
    have hEq := ginibreRingRadialAngularFactor_eq_exponentialDeviation hL Y y hYh hY i
    obtain ⟨hU, hR⟩ := hInverse (y (p i)) (y i) (r i) (hr i).1 (hr i).2
      (hSize i).1 (hSize i).2
    refine ⟨by simpa only [Γ, hEq] using hU, (norm_le_ginibreMatrixOperatorNorm _).trans ?_⟩
    simpa only [E, Γ, hEq, A, Q] using hR
  have hA : (∑ i, (B i * A i).trace) = 0 := by
    have h := sum_trace_ginibreMicroscopicLinearSource_diff_eq_zero p a D Y y hYh hY
    simp only [B, A, ginibreAngularDevLinear, Matrix.mul_smul, Matrix.trace_smul,
      ← Finset.smul_sum, h, smul_zero]
  have hBZero (i : Fin (l + 1)) : (B i).trace = 0 := by
    have hD' : D.trace = 0 := hD
    simp only [B, trace_ginibreMicroscopicLinearSource, hD', star_zero, mul_zero, add_zero]
  have hTrace (i : Fin (l + 1)) :
      (B i * (Γ i)⁻¹).trace = -(B i * A i).trace + (B i * Q i).trace + (B i * E i).trace := by
    rw [show (Γ i)⁻¹ = 1 - A i + Q i + E i by unfold E; abel]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub,
      hBZero, zero_sub]
  have hShift (i : Fin (l + 1)) :
      (ginibreRingRadialShift (fun j ↦ a + (ε : ℂ) * d j) Y i).trace -
          (ginibreRingRadialShift (fun _ ↦ a) Y i).trace =
        (ε : ℂ) * (B i * (Γ i)⁻¹).trace + (ε : ℂ)^2 * (Z i * (Γ i)⁻¹ * Dᴴ).trace := by
    rw [trace_ginibreRingRadialShift_microscopic a ε d Y i (hInv i).1]
    have h₀ : (ginibreRingRadialShift (fun _ ↦ a) Y i).trace = (‖a‖^2 : ℝ) • ((Γ i)⁻¹).trace := by
      simpa [Γ] using trace_ginibreRingRadialShift_microscopic a 0 d Y i (hInv i).1
    rw [h₀]
    change (‖a‖^2 : ℝ) • ((Γ i)⁻¹).trace + (ε : ℂ) * (B i * (Γ i)⁻¹).trace +
      (ε : ℂ)^2 * (Z i * (Γ i)⁻¹ * Dᴴ).trace - (‖a‖^2 : ℝ) • ((Γ i)⁻¹).trace = _
    abel
  have hErr : (∑ i, (B i * (Γ i)⁻¹).trace) =
      (∑ i, (B i * Q i).trace) + (∑ i, (B i * E i).trace) := by
    simp_rw [hTrace, Finset.sum_add_distrib, Finset.sum_neg_distrib, hA, neg_zero, zero_add]
  simp_rw [hShift, Finset.sum_add_distrib, ← Finset.mul_sum, hErr]
  rw [show ∀ (α β γ ε₀ : ℂ), ε₀ * (α + β) + ε₀^2 * γ - ε₀ * α - ε₀^2 * γ = ε₀ * β by
    intros; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hZ (i : Fin (l + 1)) : ‖Z i‖ ≤ (k : ℝ)^2 * ‖D‖ := by
    let T := (Y i).val
    have hT : ‖T‖ ≤ 1 :=
      (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one (Y i))
    change ‖Tᴴ * D * T‖ ≤ _
    calc
      _ ≤ (k : ℝ) * ‖Tᴴ * D‖ * ‖T‖ := norm_mul_matrix_entrywise_le _ _
      _ ≤ (k : ℝ) * ((k : ℝ) * 1 * ‖D‖) * 1 := by
        have h := norm_mul_matrix_entrywise_le Tᴴ D
        rw [Matrix.norm_conjTranspose] at h
        gcongr
        exact h.trans (by gcongr)
      _ = _ := by ring
  have hBN (i : Fin (l + 1)) : ‖B i‖ ≤ ‖a‖ * ((k : ℝ)^2 + 1) * ‖D‖ := by
    change ‖star a • Z i + a • Dᴴ‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_star, Matrix.norm_conjTranspose]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hZ i) (norm_nonneg _)) le_rfl).trans_eq (by ring)
  have hLocal (i : Fin (l + 1)) : ‖(B i * E i).trace‖ ≤ C * ‖a‖ * ‖D‖ * (r i)^3 := by
    calc
      _ ≤ (k : ℝ) * ‖B i * E i‖ := norm_trace_le_card_mul_entrywise_norm _
      _ ≤ (k : ℝ) * ((k : ℝ) * ‖B i‖ * ‖E i‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_matrix_entrywise_le _ _) (Nat.cast_nonneg _)
      _ ≤ (k : ℝ) * ((k : ℝ) * (‖a‖ * ((k : ℝ)^2 + 1) * ‖D‖) * (K * (r i)^3)) := by
        gcongr
        exact hBN i
        exact (hInv i).2
      _ = _ := by unfold C; ring
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum
    fun i _ ↦ hLocal i)) (abs_nonneg _)).trans_eq ?_
  rw [← Finset.mul_sum]
  ring

end NHBandPoisson
