module

public import PeriodicBands.RealGaussianDeterminantPressure

/-! # The real-Gaussian determinant pressure error vanishes uniformly above a width-scale dimension -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

def gaussianDeterminantPressureRate (c C₀ C₁ : ℝ) (b : ℕ) : ℝ :=
  Real.log 2 / b + Real.sqrt ((gaussianCycleError C₀ C₁ b + 2 * Real.log 8 / b) / c) +
    (gaussianCycleError C₀ C₁ b + 2 * Real.log 8 / b) / c

theorem gaussian_determinant_pressure_rate_nonnegative {c C₀ C₁ : ℝ}
    (hc : 0 < c) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (b : ℕ) :
    0 ≤ gaussianDeterminantPressureRate c C₀ C₁ b := by
  unfold gaussianDeterminantPressureRate
  exact add_nonneg (add_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg b))
    (Real.sqrt_nonneg _)) (div_nonneg (add_nonneg (gaussian_cycle_error_nonneg hC₀ hC₁ b) (by positivity)) hc.le)

theorem gaussian_determinant_pressure_rate_tendsto (c C₀ C₁ : ℝ) :
    Tendsto (gaussianDeterminantPressureRate c C₀ C₁) atTop (nhds 0) := by
  have hCast : Tendsto (fun b : ℕ => (b : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h₂ : Tendsto (fun b : ℕ => Real.log 2 / b) atTop (nhds 0) := tendsto_const_nhds.div_atTop hCast
  have h₈ : Tendsto (fun b : ℕ => 2 * Real.log 8 / b) atTop (nhds 0) := tendsto_const_nhds.div_atTop hCast
  have hE : Tendsto (fun b => (gaussianCycleError C₀ C₁ b + 2 * Real.log 8 / b) / c) atTop (nhds 0) := by
    simpa only [add_zero, zero_div] using ((gaussian_cycle_error_tendsto C₀ C₁).add h₈).div_const c
  have hS := Real.continuous_sqrt.continuousAt.tendsto.comp hE
  unfold gaussianDeterminantPressureRate
  simpa only [Function.comp_def, Real.sqrt_zero, zero_add, add_zero] using (h₂.add hS).add hE

theorem gaussian_determinant_pressure_budget {c C₀ C₁ x : ℝ} (hc : 0 < c)
    {b N : ℕ} (hb : 0 < b) (hDimension : b ≤ 2 * N)
    (hBound : x ≤ Real.log 2 / 2 +
      Real.sqrt ((N : ℝ) * ((N * gaussianCycleError C₀ C₁ b + Real.log 8) / c)) +
      (N * gaussianCycleError C₀ C₁ b + Real.log 8) / c) :
    x ≤ N * gaussianDeterminantPressureRate c C₀ C₁ b := by
  let E := gaussianCycleError C₀ C₁ b + 2 * Real.log 8 / b
  let D := N * gaussianCycleError C₀ C₁ b + Real.log 8
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hDim : (b : ℝ) ≤ 2 * N := by exact_mod_cast hDimension
  have hSmall (a : ℝ) (ha : 0 ≤ a) : a ≤ N * (2 * a / b) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hbR).mpr
    nlinarith [mul_le_mul_of_nonneg_right hDim ha]
  have hLog₂ : Real.log 2 / 2 ≤ N * (Real.log 2 / b) := by
    have h := hSmall (Real.log 2) (Real.log_nonneg (by norm_num))
    rw [show (N : ℝ) * (2 * Real.log 2 / b) = 2 * (N * (Real.log 2 / b)) by ring] at h
    linarith
  have hD : D ≤ (N : ℝ) * E := by
    have h := hSmall (Real.log 8) (Real.log_nonneg (by norm_num))
    dsimp only [D, E]
    nlinarith
  have hDc : D / c ≤ (N : ℝ) * (E / c) := by
    have h := div_le_div_of_nonneg_right hD hc.le
    simpa only [mul_div_assoc] using h
  have hS : Real.sqrt ((N : ℝ) * (D / c)) ≤ (N : ℝ) * Real.sqrt (E / c) := by
    calc
      _ ≤ Real.sqrt ((N : ℝ) ^ 2 * (E / c)) := Real.sqrt_le_sqrt (by
        have h := mul_le_mul_of_nonneg_left hDc (Nat.cast_nonneg N)
        nlinarith)
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
  change x ≤ (N : ℝ) * (Real.log 2 / b + Real.sqrt (E / c) + E / c)
  change x ≤ Real.log 2 / 2 + Real.sqrt ((N : ℝ) * (D / c)) + D / c at hBound
  nlinarith

end PeriodicBands
