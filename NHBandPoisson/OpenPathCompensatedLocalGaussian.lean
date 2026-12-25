module

public import NHBandPoisson.OpenPathGaussianPrecisionScaling
public import NHBandPoisson.OpenPathCompensatedQuantitativeTV

/-! A local cubic error permits comparison to a slightly widened Gaussian. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators Matrix

namespace NHBandPoisson

def openPathLocalPrecisionDecrease (q A L R : ℝ) : ℝ :=
  ((2 * A + L) / (2 * (1 - q) / 9)) * R

private theorem sum_abs_le_half_card_add_sum_sq {n : ℕ} (x : Fin (n + 1) → ℝ) :
    (∑ i, |x i|) ≤ (((n + 1 : ℕ) : ℝ) + ∑ i, x i ^ 2) / 2 := by
  have h (i : Fin (n + 1)) : |x i| ≤ (1 + (x i) ^ 2) / 2 := by
    nlinarith only [sq_nonneg (|x i| - 1), sq_abs (x i)]
  have hSum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i
  rw [← Finset.sum_div, Finset.sum_add_distrib] at hSum
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using hSum

theorem abs_scaledOpenPathCompensatedDensity_sub_le_widenedGaussian
    {q r W L A R : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hW : 0 < W) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hR : 0 ≤ R) (hRad : 1 ≤ Real.sqrt W * R)
    {n : ℕ} {H : (Fin (n + 1) → ℝ) → ℝ}
    (hLip : ∀ y, |H y - H 0| ≤ L * ∑ i, |y i|)
    (hCubic : ∀ y : Fin (n + 1) → ℝ, (∀ i, |y i| ≤ R) →
      |openPathCompensatedEnergy q r y - (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2| ≤
        A * R * ∑ i, y i ^ 2)
    (hb : openPathLocalPrecisionDecrease q A L R ≤ 1)
    {x : Fin (n + 1) → ℝ} (hx : x ∈ openPathIncrementCube n (Real.sqrt W * R)) :
    let b := openPathLocalPrecisionDecrease q A L R
    let d := (L / 2) * ((n + 1 : ℕ) : ℝ) * R
    |scaledOpenPathCompensatedDensity q r W H x - openPathFlatGaussianWeight q x| ≤
      Real.exp d * openPathWidenedGaussianWeight q b x - openPathFlatGaussianWeight q x := by
  intro b d
  let s := Real.sqrt W
  let y (i : Fin (n + 1)) := s⁻¹ * x i
  let M : ℝ := (n + 1 : ℕ)
  let a := 2 * (1 - q) / 9
  let X := ∑ i, x i ^ 2
  let Q := (x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2
  have hs : 0 < s := Real.sqrt_pos.mpr hW
  have ha : 0 < a := by unfold a; positivity [sub_pos.mpr hq']
  have hY : W * (∑ i, y i ^ 2) = X := by
    simp only [y, s, mul_pow, inv_pow, Real.sq_sqrt hW.le, ← Finset.mul_sum]
    rw [← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul]
  have hQ : W * ((y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) / 2) = Q := by
    have he := width_mul_openFlatQuadraticForm_scale hW q n x
    change W * (y ⬝ᵥ (openPathFlatPrecision q n *ᵥ y)) = _ at he
    unfold Q
    rw [← he]
    ring
  have he : |(-W * openPathCompensatedEnergy q r y) - (-Q)| ≤ A * R * X := by
    have h := mul_le_mul_of_nonneg_left (hCubic y (scaled_coords_abs_le_of_mem_cube hW hx)) hW.le
    rw [← hQ, ← neg_mul, ← mul_sub, abs_mul, abs_neg, abs_of_pos hW]
    refine h.trans_eq ?_
    rw [show W * (A * R * ∑ i, y i ^ 2) = A * R * (W * ∑ i, y i ^ 2) by ring, hY]
  have hRad' : s⁻¹ ≤ R := by
    rw [← one_div]
    exact (div_le_iff₀ hs).mpr (by rwa [mul_comm])
  have hSum : (∑ i, |y i|) ≤ R * ((M + X) / 2) := by
    simp only [y, abs_mul, abs_of_pos (inv_pos.mpr hs), ← Finset.mul_sum]
    exact mul_le_mul hRad' (sum_abs_le_half_card_add_sum_sq x)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hR
  have hLog : |(-W * openPathCompensatedEnergy q r y + (H y - H 0)) - (-Q)| ≤ b * Q + d := by
    rw [show (-W * openPathCompensatedEnergy q r y + (H y - H 0)) - (-Q) =
      ((-W * openPathCompensatedEnergy q r y) - (-Q)) + (H y - H 0) by ring]
    have hB : 0 ≤ b := by unfold b openPathLocalPrecisionDecrease; positivity
    have hS : b * (a * X) ≤ b * (2 * Q) := by
      apply mul_le_mul_of_nonneg_left _ hB
      have h := openPathFlatPrecision_quadratic_ge hq hq'.le n x
      change a * X ≤ _ at h
      unfold Q
      linarith only [h]
    have hBX : b * (a * X) = (2 * A + L) * R * X := by
      unfold b openPathLocalPrecisionDecrease
      change (2 * A + L) / a * R * (a * X) = _
      field_simp [ha.ne']
    rw [hBX] at hS
    refine (abs_add_le _ _).trans (add_le_add he ((hLip y).trans
      (mul_le_mul_of_nonneg_left hSum hL)) |>.trans ?_)
    unfold d
    linarith only [hS]
  have hExp := abs_exp_sub_exp_le_of_abs_sub_le hLog
  rw [sub_mul, one_mul, ← Real.exp_add] at hExp
  have hg : openPathFlatGaussianWeight q x = Real.exp (-Q) := by
    unfold openPathFlatGaussianWeight Q
    rw [neg_div]
  change |Real.exp (-W * openPathCompensatedEnergy q r y + (H y - H 0)) -
    openPathFlatGaussianWeight q x| ≤ _
  rw [hg, openPathWidenedGaussianWeight_eq_exp q b hb, ← Real.exp_add]
  have hD : d + (-(1 - b) * (x ⬝ᵥ (openPathFlatPrecision q n *ᵥ x)) / 2) = b * Q + d + -Q := by
    unfold Q
    ring
  rw [hD]
  exact hExp

end NHBandPoisson
