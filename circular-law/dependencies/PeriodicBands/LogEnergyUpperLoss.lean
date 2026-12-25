module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

/-! # The reverse loss from a logarithmic second-moment center costs at most one half -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

def relativePositiveLogEnergy (f Q : ℝ) : ℝ := max 0 (Real.log (f / Q)) / 2

theorem relative_positive_log_energy_bounds {f Q : ℝ} (hf : 0 ≤ f) (hQ : 0 < Q) :
    0 ≤ relativePositiveLogEnergy f Q ∧ relativePositiveLogEnergy f Q ≤ f / (2 * Q) := by
  have hRatio : 0 ≤ f / Q := div_nonneg hf hQ.le
  have hLog : max 0 (Real.log (f / Q)) ≤ f / Q := by
    apply max_le hRatio
    by_cases hZero : f / Q = 0
    · simp only [hZero, Real.log_zero, le_refl]
    · have hPos : 0 < f / Q := hRatio.lt_of_ne' hZero
      linarith [Real.log_le_sub_one_of_pos hPos]
  unfold relativePositiveLogEnergy
  constructor
  · positivity
  · have h := div_le_div_of_nonneg_right hLog (by norm_num : (0 : ℝ) ≤ 2)
    convert h using 1 <;> ring

theorem relative_positive_log_energy_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) (hfi : Integrable f μ)
    (hf0 : ∀ q, 0 ≤ f q) {Q : ℝ} (hQ : 0 < Q) :
    Integrable (fun q => relativePositiveLogEnergy (f q) Q) μ := by
  have hm : Measurable (fun q => relativePositiveLogEnergy (f q) Q) := by
    unfold relativePositiveLogEnergy
    fun_prop
  exact (hfi.div_const (2 * Q)).mono_nonneg hm.aestronglyMeasurable
    (ae_of_all μ (fun q => (relative_positive_log_energy_bounds (hf0 q) hQ).1))
    (ae_of_all μ (fun q => (relative_positive_log_energy_bounds (hf0 q) hQ).2))

theorem relative_positive_log_energy_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f : Ω → ℝ) (hf : Measurable f) (hfi : Integrable f μ)
    (hf0 : ∀ q, 0 ≤ f q) {Q : ℝ} (hQ : 0 < Q) (hMean : (∫ q, f q ∂μ) = Q) :
    (∫ q, relativePositiveLogEnergy (f q) Q ∂μ) ≤ 1 / 2 := by
  have hInt := relative_positive_log_energy_integrable μ f hf hfi hf0 hQ
  have h := integral_mono hInt (hfi.div_const (2 * Q)) (fun q => (relative_positive_log_energy_bounds (hf0 q) hQ).2)
  rw [integral_div, hMean] at h
  have hId : Q / (2 * Q) = (1 / 2 : ℝ) := by field_simp
  exact h.trans_eq hId

theorem relative_positive_log_energy_norm_eq {z : ℂ} (hz : z ≠ 0) {Q : ℝ} (hQ : 0 < Q) :
    relativePositiveLogEnergy (‖z‖ ^ 2) Q = max 0 (Real.log ‖z‖ - Real.log Q / 2) := by
  unfold relativePositiveLogEnergy
  rw [Real.log_div (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)) hQ.ne', Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  have hId : 2 * Real.log ‖z‖ - Real.log Q = 2 * (Real.log ‖z‖ - Real.log Q / 2) := by ring
  rw [hId]
  by_cases h : 0 ≤ Real.log ‖z‖ - Real.log Q / 2
  · rw [max_eq_right (mul_nonneg (by norm_num) h), max_eq_right h]
    ring
  · rw [max_eq_left (by nlinarith : 2 * (Real.log ‖z‖ - Real.log Q / 2) ≤ 0), max_eq_left (le_of_not_ge h)]
    norm_num

end PeriodicBands
