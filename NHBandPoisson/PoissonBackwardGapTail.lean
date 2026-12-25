module

public import NHBandPoisson.PoissonBackwardGapSurvival
public import NHBandPoisson.NearestAtomDistanceSharpAsymptotic

/-! Short reciprocal displacements of the Gaussian void asymptotic
sandwich the typical predecessor-gap tail and give its sharp prefactor. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_scaled_void_reciprocal_shift (c : ℝ) :
    Tendsto (fun s : ℝ ↦ Real.exp (Real.pi*s^2/2)*nearestAtomDistanceProbability (s+c/s))
      atTop (𝓝 (Real.exp (-Real.pi*c)/2)) := by
  have hShift : Tendsto (fun s : ℝ ↦ s+c/s) atTop atTop := by
    have hLow : Tendsto (fun s : ℝ ↦ s+(-|c|)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    refine tendsto_atTop_mono' atTop ?_ hLow
    filter_upwards [eventually_ge_atTop (1:ℝ)] with s hs
    have hs₀ : 0 < s := zero_lt_one.trans_le hs
    have hMul : (-|c|) * s ≤ -|c| := by
      simpa only [mul_one] using mul_le_mul_of_nonpos_left hs (neg_nonpos.mpr (abs_nonneg c))
    have hq : -|c| ≤ c/s := (le_div_iff₀ hs₀).mpr (hMul.trans (neg_abs_le c))
    linarith
  have hD : Tendsto (fun s : ℝ ↦ c/s) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
      (show Tendsto (fun s : ℝ ↦ s⁻¹) atTop (𝓝 0) from tendsto_inv_atTop_zero).const_mul c
  let F (u : ℝ) := Real.exp (-Real.pi*c-Real.pi*u^2/2)
  have hF : Continuous F := by unfold F; fun_prop
  have hE : Tendsto (fun s : ℝ ↦ F (c/s)) atTop (𝓝 (Real.exp (-Real.pi*c))) := by
    have h := (hF.tendsto 0).comp hD
    change Tendsto (fun s : ℝ ↦ F (c/s)) atTop (𝓝 (F 0)) at h
    simpa only [F,pow_two,mul_zero,zero_div,sub_zero] using h
  have hU := tendsto_exp_pi_mul_sq_half_mul_nearestAtomDistanceProbability.comp hShift
  have h := hE.mul hU
  change Tendsto (fun s : ℝ ↦ F (c/s)*
    (Real.exp (Real.pi*(s+c/s)^2/2)*nearestAtomDistanceProbability (s+c/s))) atTop
    (𝓝 (Real.exp (-Real.pi*c)*(1/2))) at h
  rw [mul_one_div] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  have hExp : -Real.pi*c-Real.pi*(c/s)^2/2+Real.pi*(s+c/s)^2/2 = Real.pi*s^2/2 := by
    field_simp [hs.ne']
    <;> ring
  simp only [F]
  rw [← mul_assoc,← Real.exp_add,hExp]

private theorem tendsto_scaled_void_difference_forward (c : ℝ) :
    Tendsto (fun s : ℝ ↦ (Real.exp (Real.pi*s^2/2)/s)*
      ((nearestAtomDistanceProbability s-nearestAtomDistanceProbability (s+c/s))/(c/s)))
      atTop (𝓝 (((1/2:ℝ)-Real.exp (-Real.pi*c)/2)/c)) := by
  have h := (tendsto_exp_pi_mul_sq_half_mul_nearestAtomDistanceProbability.sub
    (tendsto_scaled_void_reciprocal_shift c)).div_const c
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  change (Real.exp (Real.pi*s^2/2)*nearestAtomDistanceProbability s-
    Real.exp (Real.pi*s^2/2)*nearestAtomDistanceProbability (s+c/s))/c = _
  field_simp [hs.ne']
  <;> ring

private theorem tendsto_scaled_void_difference_backward (c : ℝ) :
    Tendsto (fun s : ℝ ↦ (Real.exp (Real.pi*s^2/2)/s)*
      ((nearestAtomDistanceProbability (s-c/s)-nearestAtomDistanceProbability s)/(c/s)))
      atTop (𝓝 ((Real.exp (Real.pi*c)/2-(1/2:ℝ))/c)) := by
  have hShift := tendsto_scaled_void_reciprocal_shift (-c)
  simp only [mul_neg,neg_neg,neg_div,← sub_eq_add_neg] at hShift
  rw [show -(-Real.pi*c) = Real.pi*c by ring] at hShift
  have h := (hShift.sub tendsto_exp_pi_mul_sq_half_mul_nearestAtomDistanceProbability).div_const c
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  change (Real.exp (Real.pi*s^2/2)*nearestAtomDistanceProbability (s-c/s)-
    Real.exp (Real.pi*s^2/2)*nearestAtomDistanceProbability s)/c = _
  field_simp [hs.ne']
  <;> ring

private theorem tendsto_forward_void_coefficient :
    Tendsto (fun c : ℝ ↦ ((1/2:ℝ)-Real.exp (-Real.pi*c)/2)/c) (𝓝[>] (0:ℝ)) (𝓝 (Real.pi/2)) := by
  have h := (((hasDerivAt_id (0:ℝ)).const_mul (-Real.pi)).exp.div_const 2).const_sub (1/2)
  simp only [id_eq, mul_zero,Real.exp_zero,one_mul,mul_one,neg_div,neg_neg] at h
  refine ((hasDerivAt_iff_tendsto_slope_left_right.mp h).2).congr fun c ↦ ?_
  simp only [slope_def_field,id_eq,mul_zero,Real.exp_zero,sub_self,sub_zero]

private theorem tendsto_backward_void_coefficient :
    Tendsto (fun c : ℝ ↦ (Real.exp (Real.pi*c)/2-(1/2:ℝ))/c) (𝓝[>] (0:ℝ)) (𝓝 (Real.pi/2)) := by
  have h := (((hasDerivAt_id (0:ℝ)).const_mul Real.pi).exp.div_const 2).sub_const (1/2)
  simp only [id_eq,mul_zero,Real.exp_zero,one_mul,mul_one] at h
  refine ((hasDerivAt_iff_tendsto_slope_left_right.mp h).2).congr fun c ↦ ?_
  simp only [slope_def_field,id_eq,mul_zero,Real.exp_zero,sub_self,sub_zero]

set_option maxHeartbeats 14000000 in
theorem tendsto_scaled_poissonBackwardGapIntensity_survival :
    Tendsto (fun s : ℝ ↦ (Real.exp (Real.pi*s^2/2)/s)*
      poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s))) atTop (𝓝 (Real.pi/2)) := by
  have hRight : ∀ᶠ c : ℝ in 𝓝[>] (0:ℝ), 0 < c := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hC : ∀ᶠ c : ℝ in 𝓝[>] (0:ℝ), b < ((1/2:ℝ)-Real.exp (-Real.pi*c)/2)/c :=
      tendsto_forward_void_coefficient (Ioi_mem_nhds hb)
    obtain ⟨c,hc,hbC⟩ := (hRight.and hC).exists
    have hLow : ∀ᶠ s : ℝ in atTop, b < (Real.exp (Real.pi*s^2/2)/s)*
        ((nearestAtomDistanceProbability s-nearestAtomDistanceProbability (s+c/s))/(c/s)) :=
      tendsto_scaled_void_difference_forward c (Ioi_mem_nhds hbC)
    filter_upwards [hLow,eventually_gt_atTop (0:ℝ)] with s hL hs
    exact hL.trans_le (mul_le_mul_of_nonneg_left
      (backwardGapIntensity_bounds_void_differenceQuotient hs.le (div_pos hc hs)).2 (by positivity))
  · intro b hb
    have hC : ∀ᶠ c : ℝ in 𝓝[>] (0:ℝ), (Real.exp (Real.pi*c)/2-(1/2:ℝ))/c < b :=
      tendsto_backward_void_coefficient (Iio_mem_nhds hb)
    obtain ⟨c,hc,hbC⟩ := (hRight.and hC).exists
    have hHigh : ∀ᶠ s : ℝ in atTop, (Real.exp (Real.pi*s^2/2)/s)*
        ((nearestAtomDistanceProbability (s-c/s)-nearestAtomDistanceProbability s)/(c/s)) < b :=
      tendsto_scaled_void_difference_backward c (Iio_mem_nhds hbC)
    filter_upwards [hHigh,eventually_ge_atTop (max 1 c)] with s hH hs
    have hs₁ : 1 ≤ s := (le_max_left _ _).trans hs
    have hs₀ : 0 < s := zero_lt_one.trans_le hs₁
    have he : (s-c/s)+c/s = s := by ring
    have hBase : 0 ≤ s-c/s := sub_nonneg.mpr ((div_le_self hc.le hs₁).trans ((le_max_right _ _).trans hs))
    have h := (backwardGapIntensity_bounds_void_differenceQuotient hBase (div_pos hc hs₀)).1
    rw [he] at h
    have hLe : poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s)) ≤
        (nearestAtomDistanceProbability (s-c/s)-nearestAtomDistanceProbability s)/(c/s) :=
      (measureReal_mono Ioi_subset_Ici_self).trans h
    exact (mul_le_mul_of_nonneg_left hLe (by positivity)).trans_lt hH

theorem tendsto_scaled_poissonBackwardGapLaw_survival :
    Tendsto (fun s : ℝ ↦ (Real.exp (Real.pi*s^2/2)/s)*
      poissonBackwardGapLaw.real (Ioi (ENNReal.ofReal s))) atTop (𝓝 (Real.pi^2/8)) := by
  have h := tendsto_scaled_poissonBackwardGapIntensity_survival.const_mul (Real.pi/4)
  have hConst : (Real.pi/4)*(Real.pi/2) = Real.pi^2/8 := by ring
  rw [hConst] at h
  apply h.congr
  intro s
  change (Real.pi/4)*((Real.exp (Real.pi*s^2/2)/s)*
    poissonBackwardGapIntensity.real (Ioi (ENNReal.ofReal s))) = _
  rw [poissonBackwardGapLaw,measureReal_ennreal_smul_apply,ENNReal.toReal_ofReal (by positivity)]
  ring

end NHBandPoisson.PlanarPoissonSample
