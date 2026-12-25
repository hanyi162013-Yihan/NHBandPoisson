module

public import NHBandPoisson.HolomorphicDiskBounds
public import NHBandPoisson.ComplexDiskDerivativeBound
public import Mathlib.Analysis.Complex.JensenFormula
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Topology.TietzeExtension

/-! A fractional mean-value bound on a disk on which a function is
holomorphic. The function need only be analytic near that disk. -/

@[expose] public section

open MeasureTheory Filter Metric Set Real MeromorphicOn
open scoped ENNReal Interval

namespace NHBandPoisson

theorem holomorphic_log_norm_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0<r) (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hc : f c≠0) :
    Real.log ‖f c‖≤circleAverage (fun z ↦ Real.log ‖f z‖) c r := by
  have hF : AnalyticOnNhd ℂ f (closedBall c |r|) := by simpa [abs_of_pos hr] using hf
  rw [hF.circleAverage_log_norm hr.ne' hc,abs_of_pos hr]
  refine le_add_of_nonneg_left (finsum_nonneg fun z ↦ ?_)
  by_cases hz : z∈closedBall c r
  · have hd : 0≤(divisor f (closedBall c r)) z := hf.divisor_nonneg z
    apply mul_nonneg (by exact_mod_cast hd)
    by_cases hcz : c=z
    · simp [hcz]
    · have hNorm : 0<‖c-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hcz)
      apply Real.log_nonneg
      rw [← div_eq_mul_inv,one_le_div hNorm]
      simpa [mem_closedBall,dist_eq_norm'] using hz
  · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,Int.cast_zero,zero_mul]

theorem holomorphic_exp_log_circleAverage_le_circleAverage_rpow {f : ℂ → ℂ} {c : ℂ} {r p : ℝ}
    (hr : 0<r) (hp : 0<p) (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hc : f c≠0) :
    Real.exp (circleAverage (fun z ↦ Real.log ‖f z‖) c r*p)≤
      circleAverage (fun z ↦ ‖f z‖^p) c r := by
  let u (z : ℂ) := Real.log ‖f z‖
  let g (z : ℂ) := ‖f z‖^p
  let S := sphere c |r|
  have hSub : S⊆closedBall c r := by rw [← abs_of_pos hr]; exact sphere_subset_closedBall
  have hIntg : CircleIntegrable g c r :=
    ((hf.continuousOn.norm.rpow_const (fun _ _ ↦ Or.inr hp.le)).mono hSub).circleIntegrable'
  have hIntu : CircleIntegrable u c r := (hf.mono hSub).meromorphicOn.circleIntegrable_log_norm
  have hNZ : ∀ᶠ z in codiscreteWithin S, f z≠0 := by
    refine codiscreteWithin_mono hSub ?_
    refine (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_closedBall c r).isPreconnected).resolve_left ?_
    exact fun h ↦ hc (h (mem_closedBall_self hr.le))
  have hEq : (fun z ↦ Real.exp (u z*p)) =ᶠ[codiscreteWithin S] g := by
    filter_upwards [hNZ] with z hz
    exact (Real.rpow_def_of_pos (norm_pos_iff.mpr hz) _).symm
  let I := uIoc (0:ℝ) (2*π)
  have hEq' : (fun t ↦ Real.exp (u (circleMap c r t)*p)) =ᵐ[volume.restrict I]
      (fun t ↦ g (circleMap c r t)) := by
    apply ae_restrict_le_codiscreteWithin measurableSet_uIoc
    apply codiscreteWithin_mono (by tauto) (circleMap_preimage_codiscrete hr.ne' hEq)
  have hU : IntegrableOn (fun t ↦ u (circleMap c r t)*p) I :=
    by simpa only [IntegrableOn,I,uIoc_of_le two_pi_pos.le] using hIntu.1.mul_const p
  have hG : IntegrableOn (fun t ↦ Real.exp (u (circleMap c r t)*p)) I :=
    (integrable_congr hEq').mpr (by simpa only [IntegrableOn,I,uIoc_of_le two_pi_pos.le] using hIntg.1)
  have hI₀ : (volume : Measure ℝ) I≠0 := by
    change (volume : Measure ℝ) (uIoc 0 (2*π))≠0
    rw [uIoc_of_le two_pi_pos.le,Real.volume_Ioc,sub_zero]
    exact ENNReal.ofReal_ne_zero_iff.mpr two_pi_pos
  have hI : (volume : Measure ℝ) I≠∞ := by
    change (volume : Measure ℝ) (uIoc 0 (2*π))≠∞
    rw [uIoc_of_le two_pi_pos.le,Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hAvg := convexOn_exp.map_set_average_le continuous_exp.continuousOn isClosed_univ
    hI₀ hI (ae_of_all _ (fun _ ↦ mem_univ _)) hU hG
  change Real.exp (⨍ t in 0..2*π, u (circleMap c r t)*p)≤
    ⨍ t in 0..2*π,Real.exp (u (circleMap c r t)*p) at hAvg
  rw [← circleAverage_eq_intervalAverage (f:=fun z ↦ u z*p) (c:=c) (R:=r),
    ← circleAverage_eq_intervalAverage (f:=fun z ↦ Real.exp (u z*p)) (c:=c) (R:=r)] at hAvg
  have hScale : circleAverage (fun z ↦ u z*p) c r=circleAverage u c r*p := by
    simp only [circleAverage_def,smul_eq_mul,intervalIntegral.integral_mul_const,mul_assoc]
  rw [hScale,circleAverage_congr_codiscreteWithin hEq hr.ne'] at hAvg
  exact hAvg

theorem holomorphic_rpow_le_circleAverage {f : ℂ → ℂ} {c : ℂ} {r p : ℝ}
    (hr : 0<r) (hp : 0<p) (hf : AnalyticOnNhd ℂ f (closedBall c r)) :
    ‖f c‖^p≤circleAverage (fun z ↦ ‖f z‖^p) c r := by
  by_cases hc : f c=0
  · rw [hc,norm_zero,Real.zero_rpow hp.ne']
    exact circleAverage_nonneg_of_nonneg (fun z _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  rw [Real.rpow_def_of_pos (norm_pos_iff.mpr hc)]
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (holomorphic_log_norm_le_circleAverage hr hf hc) hp.le)).trans
    (holomorphic_exp_log_circleAverage_le_circleAverage_rpow hr hp hf hc)

theorem holomorphic_rpow_mul_le_integral_ball_zero {f : ℂ → ℂ} {R p : ℝ}
    (hR : 0<R) (hp : 0<p) (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) :
    (3*π*R^2/8)*‖f 0‖^p≤∫ z in ball (0:ℂ) R,‖f z‖^p := by
  let K := closedBall (0:ℂ) R
  let g (z : ℂ) := ‖f z‖^p
  let F : C(K,ℝ) := ⟨fun z ↦ g z, (hf.continuousOn.norm.rpow_const
    (fun _ _ ↦ Or.inr hp.le)).domRestrict⟩
  obtain ⟨G,hG⟩ := F.exists_restrict_eq isClosed_closedBall
  have hEq : EqOn (fun z ↦ max 0 (G z)) g K := by
    intro z hz
    have h := congrArg (fun H : C(K,ℝ) ↦ H ⟨z,hz⟩) hG
    change G z=g z at h
    change max 0 (G z)=g z
    rw [h,max_eq_right (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _≤∫ z in ball (0:ℂ) R,max 0 (G z) := by
      apply mul_le_integral_disk_of_circleAverage_le (continuous_const.max G.continuous)
        (fun _ ↦ le_max_left _ _) hR (Real.rpow_nonneg (norm_nonneg _) _)
      intro r hr
      have hr₀ : 0<r := lt_trans (by positivity : 0<3*R/4) hr.1
      rw [circleAverage_congr_sphere (hEq.mono (by
        rw [abs_of_pos hr₀]
        exact sphere_subset_closedBall.trans (closedBall_subset_closedBall hr.2.le)))]
      exact holomorphic_rpow_le_circleAverage hr₀ hp (hf.mono (closedBall_subset_closedBall hr.2.le))
    _=_ := setIntegral_congr_fun measurableSet_ball (hEq.mono ball_subset_closedBall)

theorem ofReal_rpow_mul_le_lintegral_ball {f : ℂ → ℂ}
    (hm : Measurable f) {c : ℂ} {R p : ℝ} (hR : 0<R) (hp : 0<p)
    (hf : AnalyticOnNhd ℂ f (closedBall c R)) :
    ENNReal.ofReal ((3*π*R^2/8)*‖f c‖^p)≤∫⁻ z in ball c R,ENNReal.ofReal (‖f z‖^p) := by
  let g (z : ℂ) := f (z+c)
  have hC : ∀ z∈closedBall (0:ℂ) R,z+c∈closedBall c R := by
    intro z hz
    rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_right,← dist_zero_right]
  have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := by
    intro z hz
    have hAdd : AnalyticAt ℂ (fun w : ℂ ↦ w+c) z := analyticAt_id.add analyticAt_const
    exact (hf (z+c) (hC z hz)).comp (f:=fun w : ℂ ↦ w+c) hAdd
  have hInt : IntegrableOn (fun z ↦ ‖g z‖^p) (ball (0:ℂ) R) :=
    ((hg.continuousOn.norm.rpow_const (fun _ _ ↦ Or.inr hp.le)).integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  have hF : Measurable (fun z ↦ ENNReal.ofReal (‖f z‖^p)) :=
    ((continuous_norm.rpow_const (fun _ ↦ Or.inr hp.le)).measurable.comp hm).ennreal_ofReal
  have h := ENNReal.ofReal_le_ofReal (holomorphic_rpow_mul_le_integral_ball_zero hR hp hg)
  rw [ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _))] at h
  rw [← lintegral_add_center_ball hF c R]
  simpa only [g,zero_add] using h

end NHBandPoisson
