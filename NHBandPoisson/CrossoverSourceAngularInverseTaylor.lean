module

public import NHBandPoisson.GinibreAngularInverseLinear

/-! The quadratic inverse coefficient governing the trace-zero
angular source, with a uniform cubic error on a small chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverSourceAngularInverseQuadratic (X Y : M) : M :=
  ginibreAngularDevLinear X Y ^ 2 - ginibreAngularDevQuadratic X Y

theorem crossoverSourceAngularInverseQuadratic_eq (X Y : M) :
    crossoverSourceAngularInverseQuadratic X Y =
      (1 / 6 : ℂ) • (X^2 + Y^2) - (1 / 9 : ℂ) • (X - Y)^2 := by
  unfold crossoverSourceAngularInverseQuadratic ginibreAngularDevLinear ginibreAngularDevQuadratic
  rw [smul_pow, show (Complex.I / 3)^2 = -(1 / 9 : ℂ) by
    rw [div_pow, Complex.I_sq]; norm_num]
  simp only [neg_smul]
  abel

set_option maxHeartbeats 1300000 in
theorem exists_norm_crossoverSourceAngularInverse_sub_quadratic_le (hk : 0 < k) :
    ∃ δ > 0, ∃ C > 0, ∀ X Y : M, ∀ r : ℝ, 0 ≤ r → r ≤ δ →
      ginibreMatrixOperatorNorm X ≤ r → ginibreMatrixOperatorNorm Y ≤ r →
      let Γ := (1 : M) + ginibreAngularExponentialDeviation X Y
      IsUnit Γ.det ∧
      ginibreMatrixOperatorNorm (Γ⁻¹ - 1 + ginibreAngularDevLinear X Y -
        crossoverSourceAngularInverseQuadratic X Y) ≤ C * r^3 := by
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨s, K, hs, hK, hInv⟩ := exists_norm_ginibreAngularInverse_sub_linear_le hk
  let d := 3 + Real.exp 1
  let G := (k : ℝ) * K + 1
  let δ := min s 1
  let C := G * d^3 + d + d * (d + 1)
  refine ⟨δ, lt_min hs zero_lt_one, C, by unfold C G d; positivity, ?_⟩
  intro X Y r hr hrδ hX hY Γ
  let E := ginibreAngularExponentialDeviation X Y
  let A := ginibreAngularDevLinear X Y
  let B := ginibreAngularDevQuadratic X Y
  let T := ginibreAngularDevCubic X Y
  have hr₁ : r ≤ 1 := hrδ.trans (min_le_right _ _)
  obtain ⟨hA, hB, hT⟩ := norm_ginibreAngularDeviation_coefficients_le hk X Y hr hX hY
  have hRem := norm_ginibreAngularExponentialDeviation_sub_cubic_le hk X Y hr hr₁ hX hY
  obtain ⟨hE, hEA, hEAB⟩ := norm_ginibreAngularCubic_components_le E A B T hr hr₁
    (Real.exp_nonneg 1) hA hB hT hRem
  obtain ⟨hU, _, hGSmall⟩ := hInv X Y r hr (hrδ.trans (min_le_left _ _)) hX hY
  have hG : ‖Γ⁻¹ - 1‖ ≤ (k : ℝ) * K := by
    refine (ginibreMatrixOperatorNorm_le (Γ⁻¹ - 1)).trans
      (mul_le_mul_of_nonneg_left (hGSmall.trans ?_) (Nat.cast_nonneg _))
    exact mul_le_of_le_one_right hK.le hr₁
  have hΓ : ‖Γ⁻¹‖ ≤ G := by
    rw [show Γ⁻¹ = Γ⁻¹ - 1 + 1 by abel]
    exact (norm_add_le _ _).trans (add_le_add hG (by simp))
  have hCub : ‖Γ⁻¹ * E^3‖ ≤ G * d^3 * r^3 := by
    calc
      _ ≤ ‖Γ⁻¹‖ * ‖E^3‖ := norm_mul_le _ _
      _ ≤ G * (d * r)^3 := mul_le_mul hΓ ((norm_pow_le E 3).trans
        (pow_le_pow_left₀ (norm_nonneg _) hE 3)) (norm_nonneg _) (by unfold G; positivity)
      _ = _ := by ring
  have hSq : ‖E^2 - A^2‖ ≤ d * (d + 1) * r^3 := by
    rw [show E^2 - A^2 = (E - A) * E + A * (E - A) by noncomm_ring]
    calc
      _ ≤ ‖(E - A) * E‖ + ‖A * (E - A)‖ := norm_add_le _ _
      _ ≤ ‖E - A‖ * ‖E‖ + ‖A‖ * ‖E - A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ (d * r^2) * (d * r) + r * (d * r^2) := by gcongr; exact hA
      _ = _ := by ring
  refine ⟨hU, ?_⟩
  change ‖Γ⁻¹ - 1 + A - (A^2 - B)‖ ≤ _
  rw [ginibre_nonsing_inv_sub_one_eq_cubic_remainder E hU]
  rw [show -E + E^2 - ((1 : M) + E)⁻¹ * E^3 + A - (A^2 - B) =
    -(Γ⁻¹ * E^3) - (E - (A + B)) + (E^2 - A^2) by
      show _ = -( ((1 : M) + E)⁻¹ * E^3) - (E - (A + B)) + (E^2 - A^2)
      abel]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl |>.trans ?_)
  rw [norm_neg]
  exact (add_le_add (add_le_add hCub hEAB) hSq).trans_eq (by unfold C; ring)

end NHBandPoisson
