module

public import PeriodicBands.NegativeLogCutoff
public import PeriodicBands.OriginalAffineEntryMoment

/-! # The paper's first near-zero moment gives the actual Bochner endpoint logarithmic integrability -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem negative_log_abs_le_extended_loss (x : ℝ) :
    ENNReal.ofReal (negativeLog |x|) ≤ nearZeroLoss x := by
  by_cases hx : x = 0
  · simp [hx, nearZeroLoss]
  · simp only [nearZeroLoss, hx, ite_false, negativeLog, ENNReal.ofReal_max, ENNReal.ofReal_zero,
      zero_le, max_eq_right]
    exact le_refl _

theorem finite_near_zero_first_log_integrable (μ : Measure ℝ) (h : HasFiniteNearZeroMoment μ 1) :
    Integrable (fun x => negativeLog |x|) μ := by
  have hm : Measurable (fun x : ℝ => negativeLog |x|) := negativeLog_measurable.comp measurable_abs
  have hFinite : (∫⁻ x, nearZeroLoss x ∂μ) < ⊤ := by
    simpa only [HasFiniteNearZeroMoment, ENNReal.rpow_one] using h
  have hLin : (∫⁻ x, ENNReal.ofReal (negativeLog |x|) ∂μ) < ⊤ :=
    (lintegral_mono negative_log_abs_le_extended_loss).trans_lt hFinite
  exact (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all μ (fun x => negativeLog_nonneg _))).mp hLin.ne

theorem negative_log_positive_scale (c : ℝ) (hc : 0 < c) (x : ℝ) :
    negativeLog (c * |x|) ≤ negativeLog c + negativeLog |x| := by
  by_cases hx : x = 0
  · simp only [hx, abs_zero, mul_zero, negativeLog, Real.log_zero, neg_zero, max_self, add_zero]
    exact le_max_left _ _
  · have hxPos : 0 < |x| := abs_pos.mpr hx
    unfold negativeLog
    rw [Real.log_mul hc.ne' hxPos.ne']
    apply max_le
    · exact add_nonneg (le_max_left _ _) (le_max_left _ _)
    · linarith [le_max_right (0 : ℝ) (-Real.log c), le_max_right (0 : ℝ) (-Real.log |x|)]

end PeriodicBands
