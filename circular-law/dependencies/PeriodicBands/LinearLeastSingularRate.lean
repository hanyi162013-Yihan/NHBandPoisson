module

public import PeriodicBands.LinearSupportFailureBudget
public import PeriodicBands.LeastSingularFailureRate

/-! # Linear-size supports give a square-root least-singular failure rate without logarithmic factors -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def linearLeastSingularRateConstant (a B C : ℝ) (M : ℕ) : ℝ :=
  (1 + 2 * M) * (12 / a + B) + 2 * M * C * Real.sqrt (2 * (M : ℝ))

theorem linear_least_singular_rate_constant_pos {a B C : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) (M : ℕ) :
    0 < linearLeastSingularRateConstant a B C M := by
  unfold linearLeastSingularRateConstant
  positivity

theorem least_singular_base_failure_reciprocal {a B : ℝ} (ha : 0 < a) (hB : 0 ≤ B)
    {w : ℕ} (hw : 0 < w) :
    3 * Real.exp (-(a / 4) * w) + B / (w : ℝ) ^ 3 ≤ (12 / a + B) / w := by
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hExp := exp_negative_le_reciprocal (mul_pos (show 0 < a / 4 by positivity) hwR)
  have hNoise : B / (w : ℝ) ^ 3 ≤ B / w :=
    div_le_div_of_nonneg_left hB hwR (by simpa only [pow_one] using pow_le_pow_right₀ hwOne (by omega : 1 ≤ 3))
  have hSum := add_le_add (mul_le_mul_of_nonneg_left hExp (by norm_num : (0 : ℝ) ≤ 3)) hNoise
  have hAlgebra : 3 * (1 / (a / 4 * (w : ℝ))) + B / w = (12 / a + B) / w := by
    field_simp [ha.ne', hwR.ne']
    <;> ring
  have hLeft : Real.exp (-(a / 4) * (w : ℝ)) = Real.exp (-(a / 4 * (w : ℝ))) := by congr 1; ring
  rw [hLeft]
  exact hSum.trans_eq hAlgebra

theorem linear_least_singular_averaged_failure_rate {a B C : ℝ}
    (ha : 0 < a) (hB : 0 ≤ B) (hC : 0 ≤ C) {M w : ℕ} (hM : 0 < M) (hW : M ≤ w) :
    let p := 3 * Real.exp (-(a / 4) * w) + B / (w : ℝ) ^ 3
    p + (w : ℝ) / (w / M : ℕ) * (p + C / Real.sqrt (w / M : ℕ)) ≤
      linearLeastSingularRateConstant a B C M / Real.sqrt (w : ℝ) := by
  let p := 3 * Real.exp (-(a / 4) * w) + B / (w : ℝ) ^ 3
  let P := 12 / a + B
  have hw : 0 < w := hM.trans_le hW
  have hwR : (0 : ℝ) < w := Nat.cast_pos.mpr hw
  have hwOne : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hRoot : 0 < Real.sqrt (w : ℝ) := Real.sqrt_pos.mpr hwR
  have hPNonneg : 0 ≤ P := by dsimp only [P]; positivity
  have hP : p ≤ P / Real.sqrt (w : ℝ) := by
    apply (least_singular_base_failure_reciprocal ha hB hw).trans
    have h := one_div_le_one_div_of_le hRoot (Real.sqrt_le_self_iff.mpr (Or.inr hwOne))
    have h' := mul_le_mul_of_nonneg_left h hPNonneg
    simpa only [P, div_eq_mul_inv, one_mul] using h'
  have hScalar : C / Real.sqrt (w / M : ℕ) ≤ C * Real.sqrt (2 * (M : ℝ)) / Real.sqrt (w : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (linear_support_inverse_sqrt_bound hM hW) hC
    simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h
  have hSum : p + C / Real.sqrt (w / M : ℕ) ≤
      (P + C * Real.sqrt (2 * (M : ℝ))) / Real.sqrt (w : ℝ) := by
    have h := add_le_add hP hScalar
    simpa only [← add_div] using h
  have hRatio := linear_support_width_ratio_bound hM hW
  have hInner : 0 ≤ p + C / Real.sqrt (w / M : ℕ) := by dsimp only [p]; positivity
  have hProduct := mul_le_mul hRatio hSum hInner (show (0 : ℝ) ≤ 2 * M by positivity)
  exact (add_le_add hP hProduct).trans_eq (by unfold linearLeastSingularRateConstant; dsimp only [P]; ring)

end PeriodicBands
