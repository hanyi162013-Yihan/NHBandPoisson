module

public import Mathlib.Analysis.Complex.MeanValue

/-! The derivative of a holomorphic function at a disk center is
controlled by the circular mean of the absolute value of its real part. -/

@[expose] public section

open Complex Metric Real Set
open scoped ComplexConjugate

namespace NHBandPoisson

private theorem circleAverage_div_sub_center_eq_deriv {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0<R) (hf : DifferentiableOn ℂ f (closedBall c R)) :
    circleAverage (fun z ↦ f z/(z-c)) c R = deriv f c := by
  rw [circleAverage_eq_circleIntegral hR.ne']
  have he : (∮ z in C(c,R), (z-c)⁻¹ • (f z/(z-c))) =
      ∮ z in C(c,R), (1/(z-c)^2) • f z := by
    apply circleIntegral.integral_congr hR.le
    intro z _
    simp only [smul_eq_mul,div_eq_mul_inv,one_mul,pow_two,mul_inv_rev]
    ring
  rw [he,hf.deriv_eq_smul_circleIntegral hR,smul_smul,inv_mul_cancel₀,one_smul]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

set_option maxHeartbeats 1050000 in
theorem norm_deriv_le_circleAverage_abs_re {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0<R) (hf : DifferentiableOn ℂ f (closedBall c R)) :
    ‖deriv f c‖ ≤ (2/R)*circleAverage (fun z ↦ |(f z).re|) c R := by
  let F (z : ℂ) := f z/(z-c)
  let G (z : ℂ) := conj (f z)/(z-c)
  let U (z : ℂ) := ((f z).re:ℂ)/(z-c)
  let H (z : ℂ) := (z-c)*f z
  have hCont : ContinuousOn f (sphere c |R|) :=
    hf.continuousOn.mono (by rw [abs_of_pos hR]; exact sphere_subset_closedBall)
  have hz (z : ℂ) (hz : z∈sphere c |R|) : z-c≠0 := by
    have hNorm : ‖z-c‖=R := by
      simpa only [mem_sphere,dist_eq_norm,abs_of_pos hR] using hz
    exact norm_ne_zero_iff.mp (hNorm ▸ hR.ne')
  have hF : CircleIntegrable F c R :=
    (hCont.div (continuous_id.sub continuous_const).continuousOn hz).circleIntegrable'
  have hG : CircleIntegrable G c R :=
    ((continuous_conj.comp_continuousOn hCont).div (continuous_id.sub continuous_const).continuousOn hz).circleIntegrable'
  have hU : CircleIntegrable U c R :=
    (((Complex.continuous_ofReal.comp Complex.continuous_re).comp_continuousOn hCont).div
      (continuous_id.sub continuous_const).continuousOn hz).circleIntegrable'
  have hH : DifferentiableOn ℂ H (closedBall c R) :=
    (differentiableOn_id.sub (differentiableOn_const c)).mul hf
  have hHi : CircleIntegrable H c R :=
    (hH.continuousOn.mono (by rw [abs_of_pos hR]; exact sphere_subset_closedBall)).circleIntegrable'
  have hHavg : circleAverage H c R=0 := by
    have hd : DiffContOnCl ℂ H (ball c |R|) := by
      rw [abs_of_pos hR]
      exact (hH.mono closure_ball_subset_closedBall).diffContOnCl
    rw [hd.circleAverage]
    simp [H]
  have hGavg : circleAverage G c R=0 := by
    have he : EqOn G (fun z ↦ (((R:ℂ)^2)⁻¹) • conj (H z)) (sphere c |R|) := by
      intro z hzs
      have hN : ‖z-c‖=R := by simpa only [mem_sphere,dist_eq_norm,abs_of_pos hR] using hzs
      have hC : (R:ℂ)^2=conj (z-c)*(z-c) := by
        rw [Complex.conj_mul',hN]
      change conj (f z)/(z-c)=((R:ℂ)^2)⁻¹*conj ((z-c)*f z)
      rw [map_mul,mul_comm (((R:ℂ)^2)⁻¹),← div_eq_mul_inv]
      apply (div_eq_div_iff (hz z hzs) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hR.ne'))).mpr
      rw [hC]
      ring
    have hMap := Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm hHi
    rw [circleAverage_congr_sphere he,circleAverage_fun_smul]
    change ((R:ℂ)^2)⁻¹ • circleAverage (Complex.conjCLE.toContinuousLinearMap ∘ H) c R=0
    rw [hMap,hHavg]
    simp
  have hSum : (fun z ↦ F z+G z) = fun z ↦ (2:ℂ) • U z := by
    funext z
    unfold F G U
    rw [← add_div,Complex.add_conj,smul_eq_mul]
    push_cast
    ring
  have hD : deriv f c=(2:ℂ) • circleAverage U c R := by
    have h := circleAverage_fun_add hF hG
    rw [hSum,circleAverage_fun_smul,hGavg,add_zero,circleAverage_div_sub_center_eq_deriv hR hf] at h
    exact h.symm
  have hN : EqOn (fun z ↦ ‖U z‖) (fun z ↦ R⁻¹ • |(f z).re|) (sphere c |R|) := by
    intro z hz
    have h : ‖z-c‖=R := by simpa only [mem_sphere,dist_eq_norm,abs_of_pos hR] using hz
    simp only [U,norm_div,Complex.norm_real,Real.norm_eq_abs,h,smul_eq_mul]
    ring
  rw [hD,norm_smul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  calc
    _ ≤ 2*circleAverage (fun z ↦ ‖U z‖) c R :=
      mul_le_mul_of_nonneg_left norm_circleAverage_le_circleAverage_norm (by norm_num)
    _ = _ := by
      rw [circleAverage_congr_sphere hN,circleAverage_fun_smul,smul_eq_mul]
      ring

end NHBandPoisson
