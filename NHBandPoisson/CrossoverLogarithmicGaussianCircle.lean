module

public import NHBandPoisson.CrossoverLogarithmicGaussianRepresentation
public import NHBandPoisson.CrossoverCircleProbability
public import NHBandPoisson.CrossoverLogarithmicSpectrumCount
public import Mathlib.Analysis.SpecialFunctions.Integrals.PosLog

/-! The angular average of the integrated symmetric Gaussian difference
is the logarithmic disk kernel. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Real Set

namespace NHBandPoisson

private theorem log_norm_ne_zero_of_norm_ne_radius {r : ℝ} {z a : ℂ} (ha : ‖a‖=r)
    (hz : ‖z‖≠r) : z+a≠0 ∧ z-a≠0 := by
  constructor
  · intro h
    have he : z= -a := eq_neg_of_add_eq_zero_left h
    exact hz (by rw [he,norm_neg,ha])
  · intro h
    exact hz (by rw [sub_eq_zero.mp h,ha])

theorem integral_crossoverPlaneGaussianSymmetricDifference_div
    (z a : ℂ) (hz : z≠0) (hp : z+a≠0) (hm : z-a≠0) :
    (∫ t in Ioi (0:ℝ),crossoverPlaneGaussianSymmetricDifference t a z/t)=
      Real.log ‖z+a‖+Real.log ‖z-a‖-2*Real.log ‖z‖ := by
  have hz₀ := norm_pos_iff.mpr hz
  have hp₀ := norm_pos_iff.mpr hp
  have hm₀ := norm_pos_iff.mpr hm
  let f (y : ℂ) (t : ℝ) := (Real.exp (-‖z‖^2*t)-Real.exp (-‖y‖^2*t))/t
  have hF (y : ℂ) (hy : 0<‖y‖) := integrableOn_exp_difference_div_and_integral (sq_pos_of_pos hz₀) (sq_pos_of_pos hy)
  have hE (t : ℝ) : crossoverPlaneGaussianSymmetricDifference t a z/t=
      (f (z+a) t+f (z-a) t)/2 := by
    simp only [f,crossoverPlaneGaussianSymmetricDifference,crossoverPlaneGaussian,neg_mul,mul_comm t]
    ring
  simp_rw [hE]
  rw [integral_div,integral_add (hF (z+a) hp₀).1 (hF (z-a) hm₀).1,
    (hF (z+a) hp₀).2,(hF (z-a) hm₀).2,
    Real.log_div (sq_pos_of_pos hp₀).ne' (sq_pos_of_pos hz₀).ne',
    Real.log_div (sq_pos_of_pos hm₀).ne' (sq_pos_of_pos hz₀).ne']
  simp only [Real.log_pow, Nat.cast_ofNat]
  ring

private theorem circleAverage_log_norm_add_const_eq_log_max
    {r : ℝ} (hr : 0<r) (z : ℂ) :
    circleAverage (fun a : ℂ ↦ Real.log ‖z+a‖) 0 r=Real.log (max r ‖z‖) := by
  have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a:=-z) (c:=0) hr.ne'
  simp only [sub_neg_eq_add,add_comm _ z,add_zero] at h
  rw [h,Real.posLog_eq_log_max_one (mul_nonneg (inv_nonneg.mpr hr.le) (norm_nonneg _)),
    ← Real.log_mul hr.ne' (by positivity : (max 1 (r⁻¹*‖z‖))≠0)]
  congr 1
  rw [mul_max_of_nonneg _ _ hr.le, mul_one,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

private theorem circleAverage_log_norm_sub_from_const_eq_log_max
    {r : ℝ} (hr : 0<r) (z : ℂ) :
    circleAverage (fun a : ℂ ↦ Real.log ‖z-a‖) 0 r=Real.log (max r ‖z‖) := by
  have h := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a:=z) (c:=0) hr.ne'
  simp only [zero_sub,norm_neg,norm_sub_rev] at h
  have h' := circleAverage_log_norm_add_const_eq_log_max hr z
  have h'' := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog (a:=-z) (c:=0) hr.ne'
  simp only [sub_neg_eq_add,add_comm _ z,add_zero] at h''
  calc
    _ = Real.log r+Real.posLog (r⁻¹*‖z‖) := h
    _ = _ := h''.symm.trans h'

private theorem integrable_crossoverCircleProbability_of_circleIntegrable
    {f : ℂ→ℝ} {r : ℝ} (hf : Measurable f) (hI : CircleIntegrable f 0 r) :
    Integrable f (crossoverCircleProbability r) := by
  unfold crossoverCircleProbability
  refine (integrable_map_measure hf.aestronglyMeasurable
    (continuous_circleMap 0 r).measurable.aemeasurable).mpr ?_
  unfold crossoverAngleProbability
  exact hI.1.smul_measure ((ENNReal.inv_ne_top).mpr (ENNReal.ofReal_pos.mpr two_pi_pos).ne')

theorem integral_crossoverCircleProbability_integral_crossoverPlaneGaussianSymmetricDifference_div
    {r : ℝ} (hr : 0<r) (z : ℂ) (hz : z≠0) (hzR : ‖z‖≠r) :
    (∫ a,(∫ t in Ioi (0:ℝ),crossoverPlaneGaussianSymmetricDifference t a z/t)
      ∂crossoverCircleProbability r)=2*logarithmicDiskWeight r z := by
  let μ := crossoverCircleProbability r
  let f (a : ℂ) := Real.log ‖z+a‖
  let g (a : ℂ) := Real.log ‖z-a‖
  let c := 2*Real.log ‖z‖
  have hf : Measurable f := (measurable_const.add measurable_id).norm.log
  have hg : Measurable g := (measurable_const.sub measurable_id).norm.log
  have hfI : Integrable f μ := integrable_crossoverCircleProbability_of_circleIntegrable hf
    (MeromorphicOn.circleIntegrable_log_norm (f:=fun a : ℂ ↦ z+a) (fun _ _ ↦ by fun_prop))
  have hgI : Integrable g μ := integrable_crossoverCircleProbability_of_circleIntegrable hg
    (MeromorphicOn.circleIntegrable_log_norm (f:=fun a : ℂ ↦ z-a) (fun _ _ ↦ by fun_prop))
  have hEq : ∀ᵐ a ∂μ,(∫ t in Ioi (0:ℝ),crossoverPlaneGaussianSymmetricDifference t a z/t)=f a+g a-c := by
    filter_upwards [ae_mem_sphere_crossoverCircleProbability r] with a ha
    have ha' : ‖a‖=r := by simpa only [mem_sphere,dist_zero_right,abs_of_pos hr] using ha
    obtain ⟨hp,hm⟩ := log_norm_ne_zero_of_norm_ne_radius ha' hzR
    exact integral_crossoverPlaneGaussianSymmetricDifference_div z a hz hp hm
  change (∫ a,(∫ t in Ioi (0:ℝ),crossoverPlaneGaussianSymmetricDifference t a z/t) ∂μ)=_
  have hSum : (∫ a,f a+g a-c ∂μ)=(∫ a,f a ∂μ)+(∫ a,g a ∂μ)-(∫ _ : ℂ,c ∂μ) := by
    calc
      _ = (∫ a,f a+g a ∂μ)-(∫ _ : ℂ,c ∂μ) := integral_sub (hfI.add hgI) (integrable_const c)
      _ = _ := congrArg (fun v ↦ v-(∫ _ : ℂ,c ∂μ)) (integral_add hfI hgI)
  rw [integral_congr_ae hEq,hSum,
    integral_crossoverCircleProbability_eq_circleAverage hf,
    integral_crossoverCircleProbability_eq_circleAverage hg]
  change circleAverage f 0 r+circleAverage g 0 r-(∫ _ : ℂ,c ∂μ)=_
  rw [show (∫ _ : ℂ,c ∂μ)=c by simp,show circleAverage f 0 r=Real.log (max r ‖z‖) from
    circleAverage_log_norm_add_const_eq_log_max hr z,show circleAverage g 0 r=Real.log (max r ‖z‖) from
    circleAverage_log_norm_sub_from_const_eq_log_max hr z]
  by_cases h : ‖z‖≤r
  · simp only [logarithmicDiskWeight,ite_eq_left h,max_eq_left h,← div_eq_mul_inv,
      Real.log_div hr.ne' (norm_ne_zero_iff.mpr hz),c]
    ring
  · simp only [logarithmicDiskWeight,ite_eq_right h,max_eq_right (le_of_not_ge h),c,mul_zero]
    ring

end NHBandPoisson
