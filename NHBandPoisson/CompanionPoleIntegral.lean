module

public import NHBandPoisson.GaussianInverseMoment

/-! Planar integral bounds for the pole term in the local Jensen estimate. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

/-- The inverse distance to the center integrates to the circumference on
a planar disk. -/
theorem lintegral_inv_dist_ball (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z in ball w r, ENNReal.ofReal (‖z-w‖⁻¹)) = ENNReal.ofReal (2 * Real.pi * r) := by
  have hSet : ball w r = {z : ℂ | ‖z-w‖ ^ 2 < r ^ 2} := by
    ext z
    rw [mem_ball, dist_eq_norm, mem_ofPred_eq, sq_lt_sq₀ (norm_nonneg _) hr.le]
  have hPow (z : ℂ) : (‖z-w‖ ^ 2) ^ (-(1/2:ℝ)) = ‖z-w‖⁻¹ := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _) 2,
      show ((2:ℕ):ℝ) * (-(1/2:ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have hv : 0 < r^2 := sq_pos_of_pos hr
  have h := lintegral_nearPole_volume w (by norm_num : (1/2:ℝ) < 1) hv
  rw [← hSet] at h
  simp_rw [hPow] at h
  rw [h, show 1-(1/2:ℝ)=1/2 by norm_num, Real.rpow_div_two_eq_sqrt,
    Real.sqrt_sq hr.le, ← ENNReal.ofReal_mul Real.pi_pos.le]
  congr 1
  · norm_num; ring
  · exact sq_nonneg r

/-- The nonnegative pole contribution in Jensen's formula has an area
bound proportional to the square of its radius. -/
theorem lintegral_log_pole_le (w : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : ℂ, ENNReal.ofReal (Real.log (r*‖z-w‖⁻¹))) ≤
      ENNReal.ofReal (2 * Real.pi * r^2) := by
  let H (z : ℂ) := ENNReal.ofReal (Real.log (r*‖z-w‖⁻¹))
  have hS (z : ℂ) (hz : z ∉ ball w r) : H z = 0 := by
    have hR : r ≤ ‖z-w‖ := by simpa only [mem_ball, dist_eq_norm, not_lt] using hz
    have hn : 0 < ‖z-w‖ := hr.trans_le hR
    apply ENNReal.ofReal_eq_zero.mpr
    rw [← div_eq_mul_inv]
    exact Real.log_nonpos (by positivity) ((div_le_iff₀ hn).mpr (by simpa using hR))
  have hRestr :
      (∫⁻ z : ℂ, H z) = ∫⁻ z in ball w r, H z := by
    rw [← lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro z
    by_cases hz : z ∈ ball w r <;> simp [hz,hS]
  have hUpper (z : ℂ) : H z ≤ ENNReal.ofReal r * ENNReal.ofReal (‖z-w‖⁻¹) := by
    rw [← ENNReal.ofReal_mul hr.le]
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : z = w
    · subst z
      simp
    · have hp : 0 < r*‖z-w‖⁻¹ := mul_pos hr (inv_pos.mpr (norm_pos_iff.mpr (sub_ne_zero.mpr hz)))
      exact (Real.log_le_sub_one_of_pos hp).trans (sub_le_self _ zero_le_one)
  have hMeas : Measurable (fun z : ℂ ↦ ENNReal.ofReal (‖z-w‖⁻¹)) :=
    ((continuous_id.sub continuous_const).norm.measurable.inv).ennreal_ofReal
  change (∫⁻ z : ℂ, H z) ≤ _
  rw [hRestr]
  calc
    _ ≤ ∫⁻ z in ball w r, ENNReal.ofReal r * ENNReal.ofReal (‖z-w‖⁻¹) :=
      lintegral_mono hUpper
    _ = _ := by
      rw [lintegral_const_mul _ hMeas, lintegral_inv_dist_ball w hr, ← ENNReal.ofReal_mul hr.le]
      congr 1
      ring

end NHBandPoisson
