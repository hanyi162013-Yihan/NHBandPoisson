module

public import PeriodicBands.GaussianAffineLogIncrement

/-! # Explicit finite-group Gaussian logarithmic bounds in terms of the actual second moment -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

def gaussianLogMeanCost : ℝ := 4 * (18 + Real.exp 1)
def gaussianLogSquareCost : ℝ := 32 * (18 + Real.exp 1)

structure GaussianLogGapBounds {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (μ : Measure Ω) (P : Ω → EuclideanSpace ℂ κ) (s : ℕ) : Prop where
  energy_integrable : Integrable (fun x => ‖P x‖ ^ 2) μ
  log_integrable : Integrable (fun x => Real.log ‖P x‖) μ
  deviation_square_integrable : Integrable
    (fun x => (Real.log ‖P x‖ - (1 / 2) * Real.log (∫ y, ‖P y‖ ^ 2 ∂μ)) ^ 2) μ
  mean_lower : (1 / 2) * Real.log (∫ y, ‖P y‖ ^ 2 ∂μ) - gaussianLogMeanCost * s ≤
    ∫ x, Real.log ‖P x‖ ∂μ
  mean_upper : (∫ x, Real.log ‖P x‖ ∂μ) ≤ (1 / 2) * Real.log (∫ y, ‖P y‖ ^ 2 ∂μ)
  deviation_square_mean :
    (∫ x, (Real.log ‖P x‖ - (1 / 2) * Real.log (∫ y, ‖P y‖ ^ 2 ∂μ)) ^ 2 ∂μ) ≤
      gaussianLogSquareCost * (s : ℝ) ^ 2

theorem constant_gaussian_log_gap_bounds {Ω κ : Type*} [MeasurableSpace Ω] [Fintype κ]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (v : EuclideanSpace ℂ κ) :
    GaussianLogGapBounds μ (fun _ => v) 0 := by
  have hEnergy : (∫ _x : Ω, ‖v‖ ^ 2 ∂μ) = ‖v‖ ^ 2 := by simp
  have hMean : (∫ _x : Ω, Real.log ‖v‖ ∂μ) = Real.log ‖v‖ := by simp
  have hCenter : (1 / 2 : ℝ) * Real.log (∫ _x : Ω, ‖v‖ ^ 2 ∂μ) = Real.log ‖v‖ := by
    rw [hEnergy, Real.log_pow]
    norm_num
    ring
  refine ⟨integrable_const _, integrable_const _, ?_, ?_, ?_, ?_⟩
  · simpa only [hCenter, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using
      (integrable_const (0 : ℝ) : Integrable (fun _ : Ω => (0 : ℝ)) μ)
  · rw [hCenter, hMean]
    simp
  · rw [hCenter, hMean]
  · simp only [hCenter, sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero,
      Nat.cast_zero, mul_zero, le_refl]

end PeriodicBands
