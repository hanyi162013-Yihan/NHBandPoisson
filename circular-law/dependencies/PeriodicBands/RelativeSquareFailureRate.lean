module

public import PeriodicBands.LeastSingularFailureRate

/-! # Absorbing the explicit relative-square failures and constants into one constant -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem relative_square_failure_rate {N : ℕ} (hN : 0 < N) {B K : ℝ} (hB : 0 ≤ B) :
    B / (N : ℝ) ^ 3 + Real.exp (-(N : ℝ)) + K / Real.sqrt N + Real.exp (-(N : ℝ) / 2) ≤
      (B + K + 3) / Real.sqrt N := by
  have hNReal : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hNOne : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hRoot : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNReal
  have hRootN : Real.sqrt (N : ℝ) ≤ N := Real.sqrt_le_self_iff.mpr (Or.inr hNOne)
  have hCube : (N : ℝ) ≤ (N : ℝ) ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hNOne (by omega : 1 ≤ 3)
  have hOne : 1 / (N : ℝ) ≤ 1 / Real.sqrt N :=
    one_div_le_one_div_of_le hRoot hRootN
  have hFirst := div_le_div_of_nonneg_left hB hRoot (hRootN.trans hCube)
  have hExp := (exp_negative_le_reciprocal hNReal).trans hOne
  have hHalf : Real.exp (-(N : ℝ) / 2) ≤ 2 / Real.sqrt N := by
    have h := exp_negative_le_reciprocal (show 0 < (N : ℝ) / 2 by positivity)
    have h' : Real.exp (-(N : ℝ) / 2) ≤ 2 / N := by
      convert h using 1 <;> ring
    exact h'.trans (div_le_div_of_nonneg_left (by norm_num) hRoot hRootN)
  calc
    _ ≤ B / Real.sqrt N + 1 / Real.sqrt N + K / Real.sqrt N + 2 / Real.sqrt N :=
      add_le_add (add_le_add (add_le_add hFirst hExp) le_rfl) hHalf
    _ = _ := by ring

theorem relative_square_threshold_weaken {N : ℕ} (hN : 0 < N)
    {V C C₀ C₁ : ℝ} (hV : 0 ≤ V) (hC₀ : C₀ ≤ C) (hC₁ : C₁ ≤ C) :
    (1 - C * (1 + Real.log N) / N) * V - C * N ≤
      (1 - C₁ * (1 + Real.log N) / N) * V - C₀ * N := by
  have hU : 0 ≤ 1 + Real.log (N : ℝ) := by linarith [Real.log_natCast_nonneg N]
  have hε := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hU) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hMain := mul_le_mul_of_nonneg_right (sub_le_sub_left hε 1) hV
  have hCost := mul_le_mul_of_nonneg_right hC₀ (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  linarith

end PeriodicBands
