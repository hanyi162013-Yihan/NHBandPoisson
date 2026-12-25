module

public import PeriodicBands.GaussianNormalizedCycleBound
public import Mathlib.Data.Nat.Log

/-! # An explicit elementary logarithmic cutoff and a vanishing Gaussian cycle error -/

@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000

def gaussianCycleCutoff (b : ℕ) : ℕ := Nat.log 36 b

def gaussianCycleError (C₀ C₁ : ℝ) (b : ℕ) : ℝ :=
  (Real.log 3 + 2 * C₁) / (gaussianCycleCutoff b : ℝ) +
    3 * C₀ * (1 / 6 : ℝ) ^ gaussianCycleCutoff b

theorem gaussian_cycle_cutoff_pos {b : ℕ} (hb : 36 ≤ b) : 0 < gaussianCycleCutoff b :=
  Nat.log_pos (by norm_num) hb

theorem gaussian_cycle_cutoff_tendsto : Tendsto gaussianCycleCutoff atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro k
  refine ⟨36 ^ k, ?_⟩
  intro b hb
  exact Nat.le_log_of_pow_le (by norm_num) hb

theorem gaussian_cycle_error_nonneg {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (b : ℕ) :
    0 ≤ gaussianCycleError C₀ C₁ b := by
  dsimp only [gaussianCycleError]
  positivity

theorem gaussian_cycle_error_tendsto (C₀ C₁ : ℝ) :
    Tendsto (gaussianCycleError C₀ C₁) atTop (𝓝 0) := by
  have hK : Tendsto (fun b => (gaussianCycleCutoff b : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp gaussian_cycle_cutoff_tendsto
  have hInv : Tendsto (fun b => (Real.log 3 + 2 * C₁) / (gaussianCycleCutoff b : ℝ))
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hK
  have hPow : Tendsto (fun b => (1 / 6 : ℝ) ^ gaussianCycleCutoff b) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      gaussian_cycle_cutoff_tendsto
  unfold gaussianCycleError
  simpa only [mul_zero, add_zero] using hInv.add (hPow.const_mul (3 * C₀))

theorem gaussian_cycle_cutoff_log_bound {b : ℕ} (hb : 36 ≤ b) :
    Real.log (b : ℝ) ≤ 2 * (gaussianCycleCutoff b : ℝ) * Real.log 36 := by
  have hb0 : 0 < b := by omega
  have hUpper : (b : ℝ) ≤ (36 : ℝ) ^ (gaussianCycleCutoff b + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 36) b).le
  have hLog := Real.log_le_log (Nat.cast_pos.mpr hb0) hUpper
  rw [Real.log_pow] at hLog
  have hk : (1 : ℝ) ≤ gaussianCycleCutoff b := by
    exact_mod_cast gaussian_cycle_cutoff_pos hb
  have h36 : 0 < Real.log 36 := Real.log_pos (by norm_num)
  push_cast at hLog
  nlinarith

theorem gaussian_cycle_cutoff_activity_bound {b : ℕ} (hb : 36 ≤ b) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    (3 : ℝ) ^ gaussianCycleCutoff b * (2 + 2 ^ gaussianCycleCutoff b) * (C₀ / b) ≤
      3 * C₀ * (1 / 6 : ℝ) ^ gaussianCycleCutoff b := by
  let k := gaussianCycleCutoff b
  have hB : (36 : ℝ) ^ k ≤ b := by
    exact_mod_cast Nat.pow_log_le_self 36 (show b ≠ 0 by omega)
  have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hNum : (3 : ℝ) ^ k * (2 + 2 ^ k) ≤ 3 * 6 ^ k := by
    have h := mul_le_mul_of_nonneg_left (show (2 : ℝ) + 2 ^ k ≤ 3 * 2 ^ k by linarith)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) k)
    simpa only [show (6 : ℝ) = 3 * 2 by norm_num, mul_pow, mul_assoc, mul_left_comm, mul_comm] using h
  calc
    _ ≤ (3 * 6 ^ k) * (C₀ / b) := mul_le_mul_of_nonneg_right hNum (by positivity)
    _ ≤ (3 * 6 ^ k) * (C₀ / (36 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hC₀ (by positivity) hB) (by positivity)
    _ = 3 * C₀ * (1 / 6 : ℝ) ^ k := by
      rw [div_pow]
      have h36 : (36 : ℝ) ^ k = 6 ^ k * 6 ^ k := by
        rw [← mul_pow]
        norm_num
      rw [h36]
      field_simp
      <;> ring

end PeriodicBands
