module

public import NHBandPoisson.RealBisectorTime

/-! The winner on the right of a real switch has larger real
projection than the winner on the left. -/

@[expose] public section

open Metric

namespace NHBandPoisson

theorem re_lt_of_strict_distance_exchange {u v : ℂ} {a b : ℝ} (hab : a < b)
    (ha : dist u (a : ℂ) < dist v (a : ℂ)) (hb : dist v (b : ℂ) < dist u (b : ℂ)) :
    u.re < v.re := by
  have hA := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr ha)
  have hB := sub_pos.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hb)
  rw [dist_sq_diff_eq_realBisectorScore] at hA hB
  have h : 0 < (v.re-u.re)*(b-a) := by nlinarith only [hA,hB]
  exact sub_pos.mp (pos_of_mul_pos_left h (sub_nonneg.mpr hab.le))

theorem dist_lt_left_of_realBisectorTime {u v : ℂ} (hRe : u.re < v.re) {t : ℝ}
    (ht : t < realBisectorTime (u,v)) : dist u (t:ℂ) < dist v (t:ℂ) := by
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  apply sub_neg.mp
  rw [dist_sq_diff_eq_realBisectorScore]
  have h : 0 < 2*(v.re-u.re) := mul_pos (by norm_num) (sub_pos.mpr hRe)
  have hT := (lt_div_iff₀ h).mp ht
  change t*(2*(v.re-u.re)) < ‖v‖^2-‖u‖^2 at hT
  simpa only [sub_neg,mul_comm (2*(v.re-u.re)) t] using hT

theorem dist_lt_right_of_realBisectorTime {u v : ℂ} (hRe : u.re < v.re) {t : ℝ}
    (ht : realBisectorTime (u,v) < t) : dist v (t:ℂ) < dist u (t:ℂ) := by
  apply (sq_lt_sq₀ dist_nonneg dist_nonneg).mp
  apply sub_pos.mp
  rw [dist_sq_diff_eq_realBisectorScore]
  have h : 0 < 2*(v.re-u.re) := mul_pos (by norm_num) (sub_pos.mpr hRe)
  have hT := (div_lt_iff₀ h).mp ht
  change ‖v‖^2-‖u‖^2 < t*(2*(v.re-u.re)) at hT
  simpa only [sub_pos,mul_comm (2*(v.re-u.re)) t] using hT

end NHBandPoisson
