module

public import NHBandPoisson.CrossoverSpatialPhysicalWeight

/-! Small radial, angular, and block Gram increments supply the three
inverse deviations for the exact physical ordinary and pin comparison. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ

theorem crossoverSpatialRegularInverseChart (hL : 3 ≤ l + 1)
    (Q : Matrix (J × F) F ℂ) (R : J → M) (Y : J → ComplexUnitary F)
    {ρ υ γ B : ℝ} (hρ : ρ ≤ 1 / 2) (hυ : υ ≤ 3 / 4) (hB : 0 ≤ B)
    (hγ : B * (2 * γ / 3) ≤ 1 / 2)
    (hR : ∀ i, ‖R i - 1‖ ≤ ρ)
    (hY : ∀ i, ‖(Y (finRotate (l + 1) i)).val - (Y i).val‖ ≤ υ) :
    let G (i : J) := (ginibreRingBlockRows Q i)ᴴ * ginibreRingBlockRows Q i
    let S (i : J) := flagConstraintCovariance (ginibreRingAmplitudeActive i) Q
    (∀ i, IsUnit (G i).det) → (∀ i, ‖(G i)⁻¹‖ ≤ B) →
    (∀ i, ‖G (finRotate (l + 1) i) - G i‖ ≤ γ) →
    ∀ i, IsUnit (R i).det ∧ IsUnit (ginibreRingAngularLower Y i).det ∧ IsUnit (S i).det ∧
      ‖(R i)⁻¹‖ ≤ 2 ∧ ‖(ginibreRingAngularLower Y i)⁻¹‖ ≤ 2 ∧ ‖(S i)⁻¹‖ ≤ 2 * B ∧
      ‖(R i)⁻¹ - 1‖ + ‖(ginibreRingAngularLower Y i)⁻¹ - (Y i).val‖ + ‖(S i)⁻¹ - (G i)⁻¹‖ ≤
        2 * ρ + 4 * υ / 3 + (4 / 3) * B ^ 2 * γ := by
  intro G S hGu hGi hG i
  have hOne : (1 : M)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one (1 : M))
  have hRad : ‖(1 : M)⁻¹‖ * ‖R i - (1 : M)‖ ≤ 1 / 2 := by
    simpa only [hOne, norm_one, one_mul] using (hR i).trans hρ
  obtain ⟨hRU, hRi, hRd⟩ := isUnit_det_and_norm_inv_sub_inv_le_of_half_perturbation (1 : M) (R i)
    (by simp) hRad
  rw [hOne, norm_one, mul_one] at hRi
  rw [hOne, norm_one, one_pow, mul_one] at hRd
  have hYPrev : ‖(Y ((finRotate (l + 1)).symm i)).val - (Y i).val‖ ≤ υ := by
    rw [norm_sub_rev]
    simpa only [Equiv.apply_symm_apply] using hY ((finRotate (l + 1)).symm i)
  obtain ⟨hYU, hYi, hYd⟩ := isUnit_det_and_norm_ginibreRingAngularLower_inv_sub_le hL Y i hυ hYPrev (hY i)
  have hGPrev : ‖G ((finRotate (l + 1)).symm i) - G i‖ ≤ γ := by
    rw [norm_sub_rev]
    simpa only [Equiv.apply_symm_apply] using hG ((finRotate (l + 1)).symm i)
  have hEq : S i = frameMassThreePointAverage (finRotate (l + 1)) G i := by
    unfold S flagConstraintCovariance frameMassThreePointAverage
    rw [ginibreRingAmplitudeActive_crossGram hL]
  rw [hEq]
  obtain ⟨hSU, hSi, hSd⟩ := isUnit_det_and_norm_frameMassThreePointAverage_inv_sub_le G i hB
    (hGu i) (hGi i) hγ hGPrev (hG i)
  exact ⟨hRU, hYU, hSU, hRi, hYi, hSi, add_le_add
    (add_le_add (hRd.trans (mul_le_mul_of_nonneg_left (hR i) (by norm_num))) hYd) hSd⟩

end NHBandPoisson
