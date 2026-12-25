module

public import NHBandPoisson.GinibreRadialAngularChart
public import NHBandPoisson.GinibreMicroscopicSource

/-! The normalized ordinary Schur factor gives the angular source
insertion. Its scaled shift approaches the orbital matrix on a tube
of small neighboring angular differences and small radial deviations. -/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace NHBandPoisson

variable {k l : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "J" => Fin (l + 1)
local notation "U" => ComplexUnitary (Fin k)

theorem ginibreRingRadialShift_smul_source (a : ℂ) (d : Fin k → ℂ) (Y : J → U) (i : J) :
    ginibreRingRadialShift (fun j ↦ a * d j) Y i =
      (a * star a) • ginibreRingRadialShift d Y i := by
  have h : Matrix.diagonal (fun j ↦ a * d j) = a • Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [ginibreRingRadialShift, h, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ginibreRingRadialShift]
  rw [mul_comm (star a) a]

theorem ginibreRingOrdinaryRedistributedFactor_div_center
    (z : Fin k → ℂ) (X : J → M) (Y : J → U) (i : J)
    (hY : IsUnit (ginibreRingAngularLower Y i).det) (hX : IsUnit (X i).det) :
    ginibreRingOrdinaryRedistributedFactor z X Y i /
        ginibreRingOrdinaryRedistributedFactor (fun _ ↦ 0) X Y i =
      ((1 : M) + (X i)⁻¹ * ginibreRingRadialShift z Y i).det := by
  rw [ginibreRingOrdinaryRedistributedFactor_eq_radialShift z X Y i hY,
    ginibreRingOrdinaryRedistributedFactor_eq_radialShift (fun _ ↦ 0) X Y i hY]
  have hZero : ginibreRingRadialShift (fun _ ↦ 0) Y i = 0 := by
    rw [ginibreRingRadialShift]
    simp
  have hFactor : X i + ginibreRingRadialShift z Y i =
      X i * ((1 : M) + (X i)⁻¹ * ginibreRingRadialShift z Y i) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hX, Matrix.one_mul]
  have hΓ : (ginibreRingRadialAngularFactor Y i).det ≠ 0 := by
    rw [ginibreRingRadialAngularFactor, Matrix.det_mul]
    have hU := congrArg Matrix.det (complexUnitary_conjTranspose_mul (Y i))
    rw [Matrix.det_mul, Matrix.det_one] at hU
    exact mul_ne_zero hY.ne_zero (by intro h; rw [h, mul_zero] at hU; exact zero_ne_one hU)
  rw [hZero, add_zero, hFactor, Matrix.det_mul, ← mul_assoc,
    mul_div_cancel_left₀ _ (mul_ne_zero hΓ hX.ne_zero)]

private theorem norm_crossoverUnitary_entrywise_le_one (u : U) : ‖u.val‖ ≤ 1 :=
  (Matrix.norm_le_iff zero_le_one).mpr (norm_complexUnitary_entry_le_one u)

theorem norm_ginibreRingRadialAngularFactor_sub_one_le
    (hL : 3 ≤ l + 1) (Y : J → U) {η : ℝ} (hη : 0 ≤ η)
    (hNear : ∀ i, ‖(Y (finRotate (l + 1) i)).val - (Y i).val‖ ≤ η) (i : J) :
    ‖ginibreRingRadialAngularFactor Y i - (1 : M)‖ ≤ (2 * (k : ℝ) / 3) * η := by
  let j := (finRotate (l + 1)).symm i
  let j' := finRotate (l + 1) i
  let T := (Y i).val
  let V := ((Y j).val - T)ᴴ * T
  let V' := ((Y j').val - T)ᴴ * T
  have hT : Tᴴ * T = 1 := complexUnitary_conjTranspose_mul (Y i)
  have hV : ‖(Y j).val - T‖ ≤ η := by
    rw [← norm_sub_rev]
    simpa only [j, T, Equiv.apply_symm_apply] using hNear j
  have hV' : ‖(Y j').val - T‖ ≤ η := hNear i
  have hLocal (A : M) (hA : ‖A‖ ≤ η) : ‖Aᴴ * T‖ ≤ (k : ℝ) * η := by
    refine (norm_mul_matrix_entrywise_le _ _).trans ?_
    rw [Matrix.norm_conjTranspose]
    have h := mul_le_mul hA (norm_crossoverUnitary_entrywise_le_one (Y i))
      (norm_nonneg _) hη
    simpa only [mul_assoc, mul_one] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)
  have hEq : ginibreRingRadialAngularFactor Y i - (1 : M) = (1 / 3 : ℂ) • (V + V') := by
    rw [ginibreRingRadialAngularFactor, ginibreRingAngularLower_eq_neighbors hL]
    change (1 / 3 : ℂ) • ((Y j).valᴴ + Tᴴ + (Y j').valᴴ) * T - 1 = _
    simp only [V, V', Matrix.smul_mul, Matrix.add_mul, Matrix.conjTranspose_sub,
      Matrix.sub_mul, hT, smul_add, smul_sub]
    module
  rw [hEq, norm_smul]
  norm_num only [norm_div, norm_one, Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (hLocal _ hV) (hLocal _ hV'))) (by positivity)).trans_eq ?_
  ring

theorem norm_crossoverSourceAngular_sub_orbital_le
    (d : Fin k → ℂ) (Y : J → U) (R : M) (i : J) {η : ℝ}
    (hη : 0 ≤ η)
    (hΓ : IsUnit (ginibreRingRadialAngularFactor Y i).det)
    (hΓInv : ‖(ginibreRingRadialAngularFactor Y i)⁻¹‖ ≤ 2)
    (hΓNear : ‖(ginibreRingRadialAngularFactor Y i)⁻¹ - (1 : M)‖ ≤ η)
    (hRNear : ‖R⁻¹ - (1 : M)‖ ≤ η) :
    ‖R⁻¹ * ginibreRingRadialShift d Y i -
      Matrix.diagonal d * (Y i).val * (Matrix.diagonal d)ᴴ * (Y i).valᴴ‖ ≤
      (2 * (k : ℝ)^5 + (k : ℝ)^4) * ‖Matrix.diagonal d‖^2 * η := by
  let Γ := ginibreRingRadialAngularFactor Y i
  let T := (Y i).val
  let D := Matrix.diagonal d
  let B := ginibreRingRadialShift d Y i
  have hT : ‖T‖ ≤ 1 := norm_crossoverUnitary_entrywise_le_one (Y i)
  have hEstimate (Q : M) :
      ‖D * (T * Q) * Dᴴ * Tᴴ‖ ≤ (k : ℝ)^4 * ‖D‖^2 * ‖Q‖ := by
    calc
      _ ≤ (k : ℝ)^3 * ‖D‖ * ‖T * Q‖ * ‖Dᴴ‖ * ‖Tᴴ‖ := norm_mul_four_ginibre _ _ _ _
      _ ≤ (k : ℝ)^3 * ‖D‖ * ((k : ℝ) * 1 * ‖Q‖) * ‖D‖ * 1 := by
        rw [Matrix.norm_conjTranspose, Matrix.norm_conjTranspose]
        gcongr
        exact (norm_mul_matrix_entrywise_le T Q).trans (by gcongr)
      _ = _ := by ring
  have hB : B = D * (T * Γ⁻¹) * Dᴴ * Tᴴ := ginibreRingRadialShift_eq_angularInverse d Y i hΓ
  have hNormB : ‖B‖ ≤ 2 * (k : ℝ)^4 * ‖D‖^2 := by
    rw [hB]
    exact ((hEstimate _).trans (mul_le_mul_of_nonneg_left hΓInv (by positivity))).trans_eq (by ring)
  have hDiff : B - D * T * Dᴴ * Tᴴ = D * (T * (Γ⁻¹ - 1)) * Dᴴ * Tᴴ := by
    rw [hB, Matrix.mul_sub, Matrix.mul_one]
    noncomm_ring
  change ‖R⁻¹ * B - D * T * Dᴴ * Tᴴ‖ ≤ _
  rw [show R⁻¹ * B - D * T * Dᴴ * Tᴴ =
    (R⁻¹ - 1) * B + (B - D * T * Dᴴ * Tᴴ) by noncomm_ring, hDiff]
  refine (norm_add_le _ _).trans ?_
  have hR : ‖(R⁻¹ - 1) * B‖ ≤ (k : ℝ) * η * (2 * (k : ℝ)^4 * ‖D‖^2) := by
    exact (norm_mul_matrix_entrywise_le _ _).trans (by gcongr)
  exact (add_le_add hR ((hEstimate _).trans
    (mul_le_mul_of_nonneg_left hΓNear (by positivity)))).trans_eq (by ring)

end NHBandPoisson
