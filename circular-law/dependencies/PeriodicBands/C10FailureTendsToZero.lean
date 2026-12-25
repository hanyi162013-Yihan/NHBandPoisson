module

public import PeriodicBands.CoarseDimensionFailureRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The complete C.10 exceptional budget tends to zero -/

@[expose] public section
noncomputable section
open Filter
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem one_add_log_div_rpow_tendsto_zero {q : ℝ} (hq : 0 < q) :
    Tendsto (fun x : ℝ => (1 + Real.log x) / x ^ q) atTop (nhds 0) := by
  have hLog := (isLittleO_log_rpow_atTop hq).tendsto_div_nhds_zero
  have hOne : Tendsto (fun x : ℝ => 1 / x ^ q) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hq)
  simpa only [← add_div, zero_add] using hOne.add hLog

theorem coarseLeastSingularRate_tendsto_zero :
    Tendsto coarseLeastSingularRate atTop (nhds 0) := by
  have hRatio := (one_add_log_div_rpow_tendsto_zero (by norm_num : (0 : ℝ) < 1 / 3)).comp
    tendsto_natCast_atTop_atTop
  have hLimit : Tendsto (fun M : ℕ => Real.sqrt (((1 + Real.log (M : ℝ)) /
      (M : ℝ) ^ (1 / 3 : ℝ)) ^ 3)) atTop (nhds 0) := by
    simpa only [zero_pow (by norm_num : 3 ≠ 0), Real.sqrt_zero, Function.comp_def] using (hRatio.pow 3).sqrt
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hMP : (0 : ℝ) < M := by linarith
  have hL : 0 ≤ 1 + Real.log (M : ℝ) := by linarith [Real.log_nonneg hMR]
  have hB : 0 < (M : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hMP _
  have hCube : ((M : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = M := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMP.le]
    norm_num
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hL (Real.sqrt_nonneg _))).mp
  rw [Real.sq_sqrt (pow_nonneg (div_nonneg hL hB.le) 3), mul_pow,
    Real.sq_sqrt (div_nonneg hL hMP.le), div_pow, hCube]
  ring

theorem C10_exponential_failure_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun M : ℕ => (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ)))
      atTop (nhds 0) := by
  have hPower : Tendsto (fun M : ℕ => (M : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp tendsto_natCast_atTop_atTop
  have hLimit := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (16 : ℝ) c hc).comp hPower
  apply hLimit.congr'
  apply Eventually.of_forall
  intro M
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul (Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  norm_num

theorem C10_total_failure_tendsto_zero (r : ℕ) (B C C₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun M : ℕ => 2 * r * (B + C ^ 2) / (M : ℝ) ^ 3 + C₀ * coarseLeastSingularRate M +
      3 * r * (M : ℝ) ^ 2 * Real.exp (-c * (M : ℝ) ^ (1 / 8 : ℝ))) atTop (nhds 0) := by
  have hCube : Tendsto (fun M : ℕ => (M : ℝ) ^ 3) atTop atTop := by
    simpa only [Real.rpow_ofNat, Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (3 : ℝ))).comp tendsto_natCast_atTop_atTop
  have hPolynomial : Tendsto (fun M : ℕ => 2 * r * (B + C ^ 2) / (M : ℝ) ^ 3) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hCube
  have hLog := coarseLeastSingularRate_tendsto_zero.const_mul C₀
  have hExp := (C10_exponential_failure_tendsto_zero hc).const_mul (3 * (r : ℝ))
  simpa only [zero_mul, mul_zero, add_zero, mul_assoc] using (hPolynomial.add hLog).add hExp

end PeriodicBands
