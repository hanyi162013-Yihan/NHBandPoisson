module

public import NHBandPoisson.FiniteNearestTieTimes

/-! The intersection of two distance profiles with the real line
depends continuously on their labels when their real parts differ. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def realBisectorTime (p : ℂ × ℂ) : ℝ :=
  (‖p.2‖^2-‖p.1‖^2)/(2*(p.2.re-p.1.re))

theorem measurable_realBisectorTime : Measurable realBisectorTime := by
  unfold realBisectorTime
  fun_prop

theorem dist_sq_diff_eq_realBisectorScore (u v : ℂ) (t : ℝ) :
    dist u (t : ℂ)^2-dist v (t : ℂ)^2 =
      2*(v.re-u.re)*t-(‖v‖^2-‖u‖^2) := by
  simp only [dist_eq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,sub_zero]
  ring

theorem realBisectorTime_eq_of_dist_eq {u v : ℂ} {t : ℝ} (hRe : v.re ≠ u.re)
    (hDist : dist u (t : ℂ) = dist v (t : ℂ)) :
    realBisectorTime (u,v) = t := by
  have he := dist_sq_diff_eq_realBisectorScore u v t
  rw [hDist,sub_self] at he
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) (sub_ne_zero.mpr hRe))).mpr
  change ‖v‖^2-‖u‖^2 = t*(2*(v.re-u.re))
  linarith only [he]

theorem dist_eq_at_realBisectorTime {u v : ℂ} (hRe : v.re ≠ u.re) :
    dist u ((realBisectorTime (u,v)) : ℂ) = dist v ((realBisectorTime (u,v)) : ℂ) := by
  apply (pow_left_inj₀ dist_nonneg dist_nonneg (by decide : (2 : ℕ) ≠ 0)).mp
  apply sub_eq_zero.mp
  rw [dist_sq_diff_eq_realBisectorScore,realBisectorTime]
  change (2*(v.re-u.re))*((‖v‖^2-‖u‖^2)/(2*(v.re-u.re))) - (‖v‖^2-‖u‖^2) = 0
  rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hRe)),sub_self]

theorem re_ne_of_dist_eq_of_dist_zero_ne {u v : ℂ} {t : ℝ}
    (h0 : dist u 0 ≠ dist v 0) (hEq : dist u (t : ℂ) = dist v (t : ℂ)) :
    v.re ≠ u.re := by
  intro h
  have he := dist_sq_diff_eq_realBisectorScore u v t
  rw [hEq,sub_self,h,sub_self,mul_zero,zero_mul,zero_sub] at he
  have hNorm : ‖u‖^2 = ‖v‖^2 := by linarith only [he]
  exact h0 (by simpa only [dist_zero_right] using
    (pow_left_inj₀ (norm_nonneg u) (norm_nonneg v) (by decide : (2 : ℕ) ≠ 0)).mp hNorm)

theorem re_ne_of_strict_distance_exchange {u v : ℂ} {a b : ℝ}
    (ha : dist u (a : ℂ) < dist v (a : ℂ)) (hb : dist v (b : ℂ) < dist u (b : ℂ)) :
    v.re ≠ u.re := by
  intro he
  have hA := sub_neg.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr ha)
  have hB := sub_pos.mpr ((sq_lt_sq₀ dist_nonneg dist_nonneg).mpr hb)
  rw [dist_sq_diff_eq_realBisectorScore,he,sub_self,mul_zero,zero_mul] at hA hB
  exact hA.not_ge hB.le

theorem continuousAt_realBisectorTime {p : ℂ × ℂ} (hRe : p.2.re ≠ p.1.re) :
    ContinuousAt realBisectorTime p := by
  have hN : Continuous (fun p : ℂ × ℂ ↦ ‖p.2‖^2-‖p.1‖^2) :=
    (continuous_snd.norm.pow 2).sub (continuous_fst.norm.pow 2)
  have hD : Continuous (fun p : ℂ × ℂ ↦ 2*(p.2.re-p.1.re)) :=
    continuous_const.mul ((Complex.continuous_re.comp continuous_snd).sub (Complex.continuous_re.comp continuous_fst))
  exact hN.continuousAt.div hD.continuousAt (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hRe))

end NHBandPoisson
