module

public import NHBandPoisson.HolomorphicFractionalDiskMean

/-! The pointwise circular estimate used for the pinned eigenvalue
in Proposition 17.2. The small disk counts zeros with multiplicity. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Real MeromorphicOn
open scoped BigOperators

namespace NHBandPoisson

private theorem crossover_count_mul_log_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {r R : ℝ}
    (hr : 0<r) (hrR : r≤R) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hc : f c≠0) :
    Real.log ‖f c‖+
      (∑ᶠ u, (divisor f (closedBall c r) u:ℝ))*Real.log (R/r) ≤
      circleAverage (fun z ↦ Real.log ‖f z‖) c R := by
  have hR := hr.trans_le hrR
  have hJ := AnalyticOnNhd.circleAverage_log_norm (f:=f) (c:=c) hR.ne'
    (by simpa only [abs_of_pos hR] using hf) hc
  rw [abs_of_pos hR] at hJ
  rw [hJ,finsum_mul,add_comm (Real.log ‖f c‖)]
  apply add_le_add_left
  refine finsum_le_finsum ?_ ?_ fun u ↦ ?_
  · exact ((divisor f (closedBall c r)).finiteSupport (isCompact_closedBall ..)).subset fun _ _ ↦ by simp_all
  · exact ((divisor f (closedBall c R)).finiteSupport (isCompact_closedBall ..)).subset fun _ _ ↦ by simp_all
  by_cases hU : u∈closedBall c R
  · by_cases hu : u∈closedBall c r
    · have hsmall := hf.mono (closedBall_subset_closedBall hrR)
      have hSame : divisor f (closedBall c r) u=divisor f (closedBall c R) u := by
        rw [hsmall.divisor_apply hu,hf.divisor_apply hU]
      rw [hSame]
      by_cases h : u=c
      · subst u
        rw [hf.divisor_apply (mem_closedBall_self hR.le),
          (hf c (mem_closedBall_self hR.le)).analyticOrderAt_eq_zero.mpr hc]
        simp
      have hnorm : 0<‖c-u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he ↦ h he.symm))
      have hdist : ‖c-u‖≤r := by simpa only [mem_closedBall,dist_eq_norm'] using hu
      have hle : R/r≤R/‖c-u‖ :=
        div_le_div_of_nonneg_left hR.le hnorm hdist
      rw [← div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hR hr) hle)
      exact Int.cast_nonneg (show (0:ℤ)≤divisor f (closedBall c R) u from hf.divisor_nonneg u)
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu,Int.cast_zero,zero_mul]
      apply mul_nonneg
      · exact Int.cast_nonneg (show (0:ℤ)≤divisor f (closedBall c R) u from hf.divisor_nonneg u)
      · have hdist : ‖c-u‖≤R := by simpa only [mem_closedBall,dist_eq_norm'] using hU
        have hnorm : 0<‖c-u‖ := hr.trans (by simpa only [mem_closedBall,dist_eq_norm',not_le] using hu)
        rw [← div_eq_mul_inv]
        exact Real.log_nonneg ((one_le_div hnorm).mpr hdist)
  · have hu : u∉closedBall c r := fun hu ↦ hU (closedBall_subset_closedBall hrR hu)
    rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu,
      Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hU,Int.cast_zero,zero_mul,zero_mul]

theorem crossover_norm_sq_mul_exp_zero_count_le_circleAverage {f : ℂ → ℂ} {c : ℂ}
    {r b : ℝ} (hr : 0<r) (hb : 0≤b)
    (hf : AnalyticOnNhd ℂ f (closedBall c (r*Real.exp (b/2)))) :
    ‖f c‖^2*Real.exp (b*(∑ᶠ u, (divisor f (closedBall c r) u:ℝ)))≤
      circleAverage (fun z ↦ ‖f z‖^2) c (r*Real.exp (b/2)) := by
  let R := r*Real.exp (b/2)
  have hrR : r≤R := le_mul_of_one_le_right hr.le
    (Real.one_le_exp_iff.mpr (div_nonneg hb (by norm_num)))
  have hR := hr.trans_le hrR
  by_cases hc : f c=0
  · rw [hc,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_mul]
    exact circleAverage_nonneg_of_nonneg fun _ _ ↦ sq_nonneg _
  have h := crossover_count_mul_log_le_circleAverage hr hrR hf hc
  have he : Real.log (R/r)=b/2 := by
    rw [show R/r=Real.exp (b/2) by unfold R; field_simp,Real.log_exp]
  rw [he] at h
  refine le_trans (b:=Real.exp (circleAverage (fun z ↦ Real.log ‖f z‖) c R*2)) ?_ ?_
  · let A := ∑ᶠ u, (divisor f (closedBall c r) u:ℝ)
    have hE : ‖f c‖^2*Real.exp (b*A)=Real.exp ((Real.log ‖f c‖+A*(b/2))*2) := by
      rw [show (Real.log ‖f c‖+A*(b/2))*2=((2:ℕ):ℝ)*Real.log ‖f c‖+b*A by push_cast; ring,
        Real.exp_add,Real.exp_nat_mul,Real.exp_log (norm_pos_iff.mpr hc)]
    rw [hE]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by norm_num))
  · simpa only [Real.rpow_two] using
      holomorphic_exp_log_circleAverage_le_circleAverage_rpow hR
        (by norm_num : (0:ℝ)<2) hf hc

end NHBandPoisson
