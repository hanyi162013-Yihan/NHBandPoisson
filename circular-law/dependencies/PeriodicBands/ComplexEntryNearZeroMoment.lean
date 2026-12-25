module

public import PeriodicBands.FirstEndpointLogMoment

/-! # The genuine complex near-zero logarithmic hypothesis, retaining infinity at zero -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def complexNearZeroLoss (z : ℂ) : ℝ≥0∞ := nearZeroLoss ‖z‖

def HasFiniteComplexNearZeroMoment (μ : Measure ℂ) (α : ℝ) : Prop :=
  (∫⁻ z, complexNearZeroLoss z ^ α ∂μ) < ⊤

theorem complex_near_zero_loss_measurable : Measurable complexNearZeroLoss :=
  nearZeroLoss_measurable.comp measurable_norm

theorem complex_near_zero_loss_top_iff (z : ℂ) : complexNearZeroLoss z = ⊤ ↔ z = 0 := by
  simp only [complexNearZeroLoss, nearZeroLoss_eq_top_iff, norm_eq_zero]

theorem finite_complex_near_zero_moment_iff_norm_map (μ : Measure ℂ) (α : ℝ) :
    HasFiniteComplexNearZeroMoment μ α ↔ HasFiniteNearZeroMoment (Measure.map norm μ) α := by
  rw [HasFiniteNearZeroMoment, lintegral_map (nearZeroLoss_measurable.pow_const α) measurable_norm]
  rfl

theorem finite_complex_near_zero_moment_no_atom (μ : Measure ℂ) {α : ℝ} (hα : 0 < α)
    (h : HasFiniteComplexNearZeroMoment μ α) : μ {0} = 0 := by
  have hReal := finite_nearZero_moment_no_atom (Measure.map norm μ) hα
    ((finite_complex_near_zero_moment_iff_norm_map μ α).mp h)
  rw [Measure.map_apply measurable_norm (measurableSet_singleton (0 : ℝ))] at hReal
  have hSet : (norm : ℂ → ℝ) ⁻¹' {0} = {0} := by ext z; simp
  rw [hSet] at hReal
  exact hReal

theorem finite_complex_near_zero_first_negative_log_integrable (μ : Measure ℂ)
    (h : HasFiniteComplexNearZeroMoment μ 1) : Integrable (fun z : ℂ => negativeLog ‖z‖) μ := by
  have hReal := finite_near_zero_first_log_integrable (Measure.map norm μ)
    ((finite_complex_near_zero_moment_iff_norm_map μ 1).mp h)
  have hMeas : AEStronglyMeasurable (fun x : ℝ => negativeLog |x|) (Measure.map norm μ) :=
    (negativeLog_measurable.comp measurable_abs).aestronglyMeasurable
  have hPull := (integrable_map_measure hMeas measurable_norm.aemeasurable).mp hReal
  simpa only [Function.comp_def, abs_norm] using hPull

theorem centered_complex_entry_log_norm_integrable (L : CenteredUnitLaw)
    (h : HasFiniteComplexNearZeroMoment L.law 1) : Integrable (fun z : ℂ => Real.log ‖z‖) L.law := by
  have hNeg := finite_complex_near_zero_first_negative_log_integrable L.law h
  have hUpper : Integrable (fun z : ℂ => 1 + ‖z‖ ^ 2) L.law := (integrable_const 1).add L.square_integrable
  have hPoint (z : ℂ) : max 0 (Real.log ‖z‖) ≤ 1 + ‖z‖ ^ 2 := by
    apply max_le (by positivity)
    by_cases hz : z = 0
    · simp [hz]
    · have hLog := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr hz)
      nlinarith [sq_nonneg (‖z‖ - 1)]
  have hPos : Integrable (fun z : ℂ => max 0 (Real.log ‖z‖)) L.law :=
    hUpper.mono_nonneg (measurable_const.max (Real.measurable_log.comp measurable_norm)).aestronglyMeasurable
      (ae_of_all _ (fun _ => le_max_left _ _)) (ae_of_all _ hPoint)
  have hEq (z : ℂ) : Real.log ‖z‖ = max 0 (Real.log ‖z‖) - negativeLog ‖z‖ := by
    unfold negativeLog
    by_cases hz : 0 ≤ Real.log ‖z‖
    · rw [max_eq_right hz, max_eq_left (by linarith : -Real.log ‖z‖ ≤ 0), sub_zero]
    · rw [max_eq_left (le_of_not_ge hz), max_eq_right (by linarith : 0 ≤ -Real.log ‖z‖)]
      ring
  exact (hPos.sub hNeg).congr (ae_of_all _ (fun z => (hEq z).symm))

end PeriodicBands
