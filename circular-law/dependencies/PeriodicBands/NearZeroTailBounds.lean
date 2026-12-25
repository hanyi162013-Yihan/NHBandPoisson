module

public import PeriodicBands.NearZeroLoss

/-! # Exact cut events and moment-to-tail estimates for the original law -/

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

theorem ofReal_le_ofReal_iff_of_pos_left {t u : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ≤ ENNReal.ofReal u ↔ t ≤ u := by
  by_cases hu : 0 ≤ u
  · exact ENNReal.ofReal_le_ofReal_iff hu
  · have hu' : u ≤ 0 := (lt_of_not_ge hu).le
    rw [ENNReal.ofReal_of_nonpos hu']
    simp only [le_zero_iff, ENNReal.ofReal_eq_zero]
    constructor <;> intro h <;> linarith

theorem nearZeroLoss_tail_iff {t : ℝ} (ht : 0 < t) (x : ℝ) :
    ENNReal.ofReal t ≤ nearZeroLoss x ↔ |x| ≤ Real.exp (-t) := by
  by_cases hx : x = 0
  · simp [nearZeroLoss, hx, (Real.exp_pos (-t)).le]
  · rw [nearZeroLoss, if_neg hx, ofReal_le_ofReal_iff_of_pos_left ht]
    have habs : 0 < |x| := abs_pos.mpr hx
    rw [← Real.log_le_iff_le_exp habs]
    constructor <;> intro h <;> linarith

theorem nearZeroTail_eq_smallBall (μ : Measure ℝ) {t : ℝ} (ht : 0 < t) :
    nearZeroTail μ t = μ {x | |x| ≤ Real.exp (-t)} := by
  unfold nearZeroTail
  congr 1
  ext x
  exact nearZeroLoss_tail_iff ht x

theorem nearZeroLoss_eq_zero_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : nearZeroLoss x = 0 := by
  have hx0 : x ≠ 0 := by intro h; norm_num [h] at hx
  rw [nearZeroLoss, if_neg hx0]
  exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (Real.log_nonneg hx))

theorem atom_zero_le_nearZeroTail (μ : Measure ℝ) (t : ℝ) : μ {0} ≤ nearZeroTail μ t := by
  apply measure_mono
  intro x hx
  have hx0 : x = 0 := hx
  subst x
  change ENNReal.ofReal t ≤ nearZeroLoss 0
  rw [nearZeroLoss_zero]
  exact le_top

theorem nearZeroTail_moment_bound (μ : Measure ℝ) {α : ℝ} (hα : 0 ≤ α) (t : ℝ) :
    ENNReal.ofReal t ^ α * nearZeroTail μ t ≤ ∫⁻ x, nearZeroLoss x ^ α ∂μ := by
  calc
    _ ≤ ENNReal.ofReal t ^ α * μ {x | ENNReal.ofReal t ^ α ≤ nearZeroLoss x ^ α} := by
      gcongr
      apply measure_mono
      intro x hx
      exact ENNReal.rpow_le_rpow hx hα
    _ ≤ _ := mul_meas_ge_le_lintegral₀ (nearZeroLoss_measurable.pow_const α).aemeasurable _

theorem nearZeroTail_real_moment_bound (μ : Measure ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hfin : HasFiniteNearZeroMoment μ α) {t : ℝ} (ht : 0 < t) :
    (nearZeroTail μ t).toReal * t ^ α ≤ (∫⁻ x, nearZeroLoss x ^ α ∂μ).toReal := by
  have h := ENNReal.toReal_mono hfin.ne (nearZeroTail_moment_bound μ hα t)
  rw [ENNReal.toReal_mul, ENNReal.ofReal_rpow_of_nonneg ht.le hα,
    ENNReal.toReal_ofReal (Real.rpow_nonneg ht.le α)] at h
  simpa only [mul_comm] using h

theorem nearZeroTail_real_le (μ : Measure ℝ) {α : ℝ} (hα : 0 ≤ α)
    (hfin : HasFiniteNearZeroMoment μ α) {t : ℝ} (ht : 0 < t) :
    (nearZeroTail μ t).toReal ≤ (∫⁻ x, nearZeroLoss x ^ α ∂μ).toReal / t ^ α := by
  exact (le_div_iff₀ (Real.rpow_pos_of_pos ht α)).mpr (nearZeroTail_real_moment_bound μ hα hfin ht)

end PeriodicBands
