module

public import NHBandPoisson.SharedNearestGaussianBounds

/-! The large-distance coincidence probability has quadratic
logarithmic rate minus pi divided by two. -/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem log_nearestAtomDistanceProbability_lower {r : ℝ} (hr : 0 ≤ r) :
    Real.log Real.pi - 2 * Real.pi * (r / 2 + 1)^2 ≤ Real.log (nearestAtomDistanceProbability r) := by
  have h := nearestAtomDistanceProbability_gaussian_lower hr (η := 1) zero_lt_one
  rw [one_pow, mul_one] at h
  have hlog := Real.log_le_log (mul_pos Real.pi_pos (Real.exp_pos _)) h
  rw [Real.log_mul Real.pi_ne_zero (Real.exp_ne_zero _), Real.log_exp] at hlog
  linarith only [hlog]

theorem log_nearestAtomDistanceProbability_upper {r : ℝ} (hr : 0 ≤ r) :
    Real.log (nearestAtomDistanceProbability r) ≤ Real.log (1 + r^2) + Real.pi / 2 - Real.pi * r^2 / 2 := by
  have hR : 0 < 1 + r^2 := by positivity
  let s := (1 + r^2)⁻¹
  have hs : 0 < s := inv_pos.mpr hR
  have hs1 : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg r])
  have h := nearestAtomDistanceProbability_gaussian_upper hr hs hs1
  have hLog := Real.log_le_log (nearestAtomDistanceProbability_pos r) h
  rw [Real.log_mul (inv_ne_zero hs.ne') (Real.exp_ne_zero _), Real.log_exp,
    show s⁻¹ = 1 + r^2 from inv_inv _] at hLog
  have hS : s * r^2 ≤ 1 := by
    change (1 + r^2)⁻¹ * r^2 ≤ 1
    rw [inv_mul_eq_div]
    exact (div_le_one₀ hR).mpr (by linarith)
  have hPi := mul_le_mul_of_nonneg_left hS (show 0 ≤ Real.pi / 2 by positivity)
  linarith only [hLog, hPi,
    show -(1 - s) * (Real.pi * r^2 / 2) = Real.pi / 2 * (s * r^2) - Real.pi * r^2 / 2 by ring]

theorem tendsto_log_nearestAtomDistanceProbability_div_sq :
    Tendsto (fun r : ℝ ↦ Real.log (nearestAtomDistanceProbability r) / r^2) atTop (𝓝 (-Real.pi / 2)) := by
  let L (r : ℝ) := (Real.log Real.pi - 2 * Real.pi * (r / 2 + 1)^2) / r^2
  let U (r : ℝ) := (Real.log (1 + r^2) + Real.pi / 2 - Real.pi * r^2 / 2) / r^2
  have hSq : Tendsto (fun r : ℝ ↦ r^2) atTop atTop := tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)
  have hIv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hIvs : Tendsto (fun r : ℝ ↦ (r^2)⁻¹) atTop (𝓝 0) := hIv.comp hSq
  have hLog : Tendsto (fun r : ℝ ↦ Real.log (1 + r^2) / r^2) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ Real.log x / (x - 1)) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, sub_eq_add_neg] using Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
    have hShift : Tendsto (fun r : ℝ ↦ 1 + r^2) atTop atTop :=
      tendsto_atTop_mono (fun r ↦ by linarith) hSq
    have hC := h.comp hShift
    change Tendsto (fun r : ℝ ↦ Real.log (1 + r^2) / ((1 + r^2) - 1)) atTop (𝓝 0) at hC
    simpa only [add_sub_cancel_left] using hC
  have hL : Tendsto L atTop (𝓝 (-Real.pi / 2)) := by
    have h := ((tendsto_const_nhds (x := -Real.pi / 2)).sub
      (hIv.const_mul (2 * Real.pi))).add (hIvs.const_mul (Real.log Real.pi - 2 * Real.pi))
    rw [mul_zero, sub_zero, mul_zero, add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold L
    field_simp [hr.ne']
    ring
  have hU : Tendsto U atTop (𝓝 (-Real.pi / 2)) := by
    have h := (hLog.add (hIvs.const_mul (Real.pi / 2))).sub (tendsto_const_nhds (x := Real.pi / 2))
    rw [mul_zero, add_zero, zero_sub, ← neg_div] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    unfold U
    field_simp [hr.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦
      div_le_div_of_nonneg_right (log_nearestAtomDistanceProbability_lower hr) (sq_nonneg r)
  · exact (eventually_ge_atTop (0 : ℝ)).mono fun r hr ↦
      div_le_div_of_nonneg_right (log_nearestAtomDistanceProbability_upper hr) (sq_nonneg r)

end NHBandPoisson.PlanarPoissonSample
