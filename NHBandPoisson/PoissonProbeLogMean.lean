module

public import NHBandPoisson.HolomorphicFractionalDiskMean

/-! Logarithmic disk means for the normalized derivative test in Section 7.2. -/

@[expose] public noncomputable section

open MeasureTheory Filter Metric Set Real MeromorphicOn
open scoped ENNReal Interval

namespace NHBandPoisson

def poissonProbeLog (w : ℂ) : ℝ := Real.log (max 1 ‖w‖)

theorem poissonProbeLog_nonneg (w : ℂ) : 0 ≤ poissonProbeLog w :=
  Real.log_nonneg (le_max_left _ _)

theorem continuous_poissonProbeLog : Continuous poissonProbeLog :=
  (continuous_const.max continuous_norm).log
    (fun _ ↦ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne')

theorem poissonProbeLog_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall c r)) :
    poissonProbeLog (f c) ≤ circleAverage (fun z ↦ poissonProbeLog (f z)) c r := by
  rcases le_or_gt ‖f c‖ 1 with h|h
  · rw [poissonProbeLog,max_eq_left h,Real.log_one]
    exact circleAverage_nonneg_of_nonneg (fun z _ ↦ poissonProbeLog_nonneg _)
  have hs : sphere c |r| ⊆ closedBall c r := by rw [abs_of_pos hr]; exact sphere_subset_closedBall
  rw [poissonProbeLog,max_eq_right h.le]
  refine (holomorphic_log_norm_le_circleAverage hr hf (norm_pos_iff.mp (by linarith))).trans
    (circleAverage_mono ((hf.mono hs).meromorphicOn.circleIntegrable_log_norm)
      (continuous_poissonProbeLog.comp_continuousOn (hf.mono hs).continuousOn).circleIntegrable' ?_)
  intro z _
  by_cases hz : f z = 0
  · simpa [hz] using poissonProbeLog_nonneg (f z)
  exact Real.log_le_log (norm_pos_iff.mpr hz) (le_max_right _ _)

theorem poissonProbeLog_mul_le_integral_ball_zero {f : ℂ → ℂ} {R : ℝ}
    (hR : 0<R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    (3*π*R^2/8)*poissonProbeLog (f 0)≤∫ z in ball (0:ℂ) R,poissonProbeLog (f z) := by
  let K := closedBall (0:ℂ) R
  let g (z : ℂ) := poissonProbeLog (f z)
  let F : C(K,ℝ) := ⟨fun z ↦ g z, (continuous_poissonProbeLog.comp_continuousOn hf.continuousOn).domRestrict⟩
  obtain ⟨G,hG⟩ := F.exists_restrict_eq isClosed_closedBall
  have hEq : EqOn (fun z ↦ max 0 (G z)) g K := by
    intro z hz
    have h := congrArg (fun H : C(K,ℝ) ↦ H ⟨z,hz⟩) hG
    change G z=g z at h
    change max 0 (G z)=g z
    rw [h,max_eq_right (poissonProbeLog_nonneg _)]
  calc
    _≤∫ z in ball (0:ℂ) R,max 0 (G z) := by
      apply mul_le_integral_disk_of_circleAverage_le (continuous_const.max G.continuous)
        (fun _ ↦ le_max_left _ _) hR (poissonProbeLog_nonneg _)
      intro r hr
      have hr₀ : 0<r := lt_trans (by positivity : 0<3*R/4) hr.1
      rw [circleAverage_congr_sphere (hEq.mono (by
        rw [abs_of_pos hr₀]
        exact sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le)))]
      exact poissonProbeLog_le_circleAverage hr₀ (hf.mono (closedBall_subset_closedBall hr.2.le))
    _=_ := setIntegral_congr_fun measurableSet_ball (hEq.mono ball_subset_closedBall)

theorem ofReal_poissonProbeLog_mul_le_lintegral_ball {f : ℂ → ℂ}
    (hm : Measurable f) {c : ℂ} {R : ℝ} (hR : 0<R)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    ENNReal.ofReal ((3*π*R^2/8)*poissonProbeLog (f c))≤∫⁻ z in ball c R,ENNReal.ofReal (poissonProbeLog (f z)) := by
  let g (z : ℂ) := f (z+c)
  have hC : ∀ z∈closedBall (0:ℂ) R,z+c∈closedBall c R := by
    intro z hz
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_right,← dist_zero_right]
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := by
    intro z hz
    have hAdd : AnalyticAt ℂ (fun w : ℂ ↦ w+c) z := analyticAt_id.add analyticAt_const
    exact (hf (z+c) (hC z hz)).comp (f:=fun w : ℂ ↦ w+c) hAdd
  have hInt : IntegrableOn (fun z ↦ poissonProbeLog (g z)) (ball (0:ℂ) R) :=
    ((continuous_poissonProbeLog.comp_continuousOn hg.continuousOn).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hF : Measurable (fun z ↦ ENNReal.ofReal (poissonProbeLog (f z))) :=
    (continuous_poissonProbeLog.measurable.comp hm).ennreal_ofReal
  have h := ENNReal.ofReal_le_ofReal (poissonProbeLog_mul_le_integral_ball_zero hR hg)
  rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun _ ↦ poissonProbeLog_nonneg _))] at h
  rw [← lintegral_add_center_ball hF c R]
  simpa only [g,zero_add] using h

end NHBandPoisson

