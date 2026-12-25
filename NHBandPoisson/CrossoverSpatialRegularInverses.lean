module

public import NHBandPoisson.GinibreL2InversePerturbation
public import NHBandPoisson.GinibreRingAngularLower
public import NHBandPoisson.SchurFlagFrameAction

/-! The inverses appearing in the ordinary and pin weights follow the
radial, angular, and height deviations on the regular chart. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {l k : ℕ}
local notation "J" => Fin (l + 1)
local notation "F" => Fin (k + 1)
local notation "M" => Matrix F F ℂ

theorem isUnit_det_and_norm_inv_sub_inv_le_of_half_perturbation (A₀ A : M)
    (hA₀ : IsUnit A₀.det) (hSmall : ‖A₀⁻¹‖ * ‖A - A₀‖ ≤ 1 / 2) :
    IsUnit A.det ∧ ‖A⁻¹‖ ≤ 2 * ‖A₀⁻¹‖ ∧ ‖A⁻¹ - A₀⁻¹‖ ≤ 2 * ‖A₀⁻¹‖ ^ 2 * ‖A - A₀‖ := by
  obtain ⟨hA, hInv⟩ := isUnit_det_ginibrePerturbed_and_inverse_le A₀ A hA₀ (by norm_num) hSmall
  norm_num at hInv
  refine ⟨hA, hInv, ?_⟩
  rw [Matrix.inv_sub_inv (iff_of_true ((Matrix.isUnit_iff_isUnit_det _).mpr hA)
    ((Matrix.isUnit_iff_isUnit_det _).mpr hA₀))]
  calc
    _ ≤ ‖A⁻¹‖ * ‖A₀ - A‖ * ‖A₀⁻¹‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (2 * ‖A₀⁻¹‖) * ‖A₀ - A‖ * ‖A₀⁻¹‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hInv (norm_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [norm_sub_rev]; ring

private theorem norm_threePoint_average_sub_le (A B C : M) {η : ℝ}
    (hA : ‖A - B‖ ≤ η) (hC : ‖C - B‖ ≤ η) :
    ‖(1 / 3 : ℂ) • (A + B + C) - B‖ ≤ 2 * η / 3 := by
  have h : (1 / 3 : ℂ) • (A + B + C) - B = (1 / 3 : ℂ) • ((A - B) + (C - B)) := by
    module
  rw [h, norm_smul]
  have hNorm : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by
    rw [norm_div, norm_one, ← Complex.ofReal_ofNat, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  rw [hNorm]
  exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hA hC)) (by norm_num)).trans_eq (by ring)

theorem isUnit_det_and_norm_ginibreRingAngularLower_inv_sub_le
    (hL : 3 ≤ l + 1) (Y : J → ComplexUnitary F) (i : J) {η : ℝ} (hη : η ≤ 3 / 4)
    (hPrev : ‖(Y ((finRotate (l + 1)).symm i)).val - (Y i).val‖ ≤ η)
    (hNext : ‖(Y (finRotate (l + 1) i)).val - (Y i).val‖ ≤ η) :
    IsUnit (ginibreRingAngularLower Y i).det ∧ ‖(ginibreRingAngularLower Y i)⁻¹‖ ≤ 2 ∧
      ‖(ginibreRingAngularLower Y i)⁻¹ - (Y i).val‖ ≤ 4 * η / 3 := by
  let A₀ := (Y i).valᴴ
  let A := ginibreRingAngularLower Y i
  have hA₀ : IsUnit A₀.det := Matrix.isUnit_det_of_right_inverse (complexUnitary_conjTranspose_mul (Y i))
  have hInv₀ : A₀⁻¹ = (Y i).val := Matrix.inv_eq_right_inv (complexUnitary_conjTranspose_mul (Y i))
  have hNorm₀ : ‖A₀⁻¹‖ = 1 := hInv₀ ▸ CStarRing.norm_coe_unitary (Y i)
  have hDiff : ‖A - A₀‖ ≤ 2 * η / 3 := by
    unfold A A₀
    rw [ginibreRingAngularLower_eq_neighbors hL]
    apply norm_threePoint_average_sub_le
    · rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]; exact hPrev
    · rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]; exact hNext
  have hSmall : ‖A₀⁻¹‖ * ‖A - A₀‖ ≤ 1 / 2 := by rw [hNorm₀, one_mul]; linarith only [hDiff, hη]
  obtain ⟨hA, hInv, hBound⟩ := isUnit_det_and_norm_inv_sub_inv_le_of_half_perturbation A₀ A hA₀ hSmall
  rw [hNorm₀, mul_one] at hInv
  rw [hNorm₀, hInv₀, one_pow, mul_one] at hBound
  exact ⟨hA, hInv, hBound.trans ((mul_le_mul_of_nonneg_left hDiff (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring))⟩

theorem isUnit_det_and_norm_frameMassThreePointAverage_inv_sub_le
    (F₀ : J → M) (i : J) {η B : ℝ}
    (hB : 0 ≤ B) (hF : IsUnit (F₀ i).det) (hFi : ‖(F₀ i)⁻¹‖ ≤ B)
    (hη : B * (2 * η / 3) ≤ 1 / 2)
    (hPrev : ‖F₀ ((finRotate (l + 1)).symm i) - F₀ i‖ ≤ η)
    (hNext : ‖F₀ (finRotate (l + 1) i) - F₀ i‖ ≤ η) :
    let A := frameMassThreePointAverage (finRotate (l + 1)) F₀ i
    IsUnit A.det ∧ ‖A⁻¹‖ ≤ 2 * B ∧ ‖A⁻¹ - (F₀ i)⁻¹‖ ≤ (4 / 3) * B ^ 2 * η := by
  intro A
  have hDiff : ‖A - F₀ i‖ ≤ 2 * η / 3 := norm_threePoint_average_sub_le _ _ _ hPrev hNext
  have hSmall : ‖(F₀ i)⁻¹‖ * ‖A - F₀ i‖ ≤ 1 / 2 :=
    (mul_le_mul hFi hDiff (norm_nonneg _) hB).trans hη
  obtain ⟨hA, hInv, hBound⟩ := isUnit_det_and_norm_inv_sub_inv_le_of_half_perturbation (F₀ i) A hF hSmall
  refine ⟨hA, hInv.trans (mul_le_mul_of_nonneg_left hFi (by norm_num)), hBound.trans ?_⟩
  calc
    _ ≤ (2 * B ^ 2) * (2 * η / 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hFi 2) (by norm_num))
        hDiff (norm_nonneg _) (by positivity)
    _ = _ := by ring

end NHBandPoisson
