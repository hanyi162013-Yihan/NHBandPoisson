module

public import NHBandPoisson.UnitIntervalPeriodicModes

/-! Integration of the bridge covariance kernel against the periodic modes. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

private theorem integral_time_mul_cos {v : ℝ} (hv : v ≠ 0) (a b : ℝ) :
    (∫ t in a..b, t*Real.cos (v*t)) =
      (v*b*Real.sin (v*b)+Real.cos (v*b))/v^2 -
        (v*a*Real.sin (v*a)+Real.cos (v*a))/v^2 := by
  let S (t : ℝ) := (v*t*Real.sin (v*t)+Real.cos (v*t))/v^2
  change _ = S b-S a
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have hV := (hasDerivAt_id t).const_mul v
    have h := ((hV.mul hV.sin).add hV.cos).div_const (v^2)
    convert h using 1
    · rfl
    · simp only [id_eq]
      field_simp [hv]
      ring
  · exact (continuous_id.mul (Real.continuous_cos.comp
      (continuous_id.const_mul v))).intervalIntegrable _ _

private theorem integral_one_sub_time_mul_cos {v : ℝ} (hv : v ≠ 0) (a b : ℝ) :
    (∫ t in a..b, (1-t)*Real.cos (v*t)) =
      ((v-v*b)*Real.sin (v*b)-Real.cos (v*b))/v^2 -
        ((v-v*a)*Real.sin (v*a)-Real.cos (v*a))/v^2 := by
  let S (t : ℝ) := ((v-v*t)*Real.sin (v*t)-Real.cos (v*t))/v^2
  change _ = S b-S a
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t _
    have hV := (hasDerivAt_id t).const_mul v
    have h := (((hasDerivAt_const t v).sub hV).mul hV.sin).sub hV.cos
    have hd := h.div_const (v^2)
    convert hd using 1
    · rfl
    · simp only [id_eq,Pi.sub_apply]
      field_simp [hv]
      ring
  · exact ((continuous_const.sub continuous_id).mul
      (Real.continuous_cos.comp (continuous_id.const_mul v))).intervalIntegrable _ _

set_option maxHeartbeats 9000000 in
private theorem integral_bridgeKernel_mul_periodicCosine (n : ℕ) {s : ℝ}
    (hs : s ∈ Icc 0 1) :
    (∫ t, unitIntervalBridgeCovarianceKernel s t*unitIntervalPeriodicWave n false t
      ∂unitIntervalUniformReal) =
      (unitIntervalPeriodicWave n false s-1)/(unitIntervalPeriodicFrequency n)^2 := by
  let v := unitIntervalPeriodicFrequency n
  let k (t : ℝ) := unitIntervalBridgeCovarianceKernel s t*Real.cos (v*t)
  have hv : v ≠ 0 := (unitIntervalPeriodicFrequency_pos n).ne'
  have hCos : Real.cos v = 1 := cos_unitIntervalPeriodicFrequency n
  have hk : Continuous k := (continuous_unitIntervalBridgeCovarianceKernel.comp
    (continuous_const.prodMk continuous_id)).mul (Real.continuous_cos.comp (continuous_id.const_mul v))
  have h₁ : (∫ t in 0..s, k t) = (1-s)*(∫ t in 0..s, t*Real.cos (v*t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.1] at ht
    change (min s t-s*t)*Real.cos (v*t) = _
    rw [min_eq_right ht.2]
    ring
  have h₂ : (∫ t in s..1, k t) = s*(∫ t in s..1, (1-t)*Real.cos (v*t)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs.2] at ht
    change (min s t-s*t)*Real.cos (v*t) = _
    rw [min_eq_left ht.1]
    ring
  change (∫ t, k t ∂unitIntervalUniformReal) = (Real.cos (v*s)-1)/v^2
  rw [unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one),
    ← intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable 0 s)
      (hk.intervalIntegrable s 1),
    h₁,h₂,integral_time_mul_cos hv,integral_one_sub_time_mul_cos hv]
  simp only [mul_zero,Real.sin_zero,Real.cos_zero,zero_add,mul_one,sub_self,zero_mul,zero_sub,hCos]
  ring

theorem integral_unitIntervalBridgeCovarianceKernel_mul_periodicWave
    (n : ℕ) (b : Bool) {s : ℝ} (hs : s ∈ Icc 0 1) :
    (∫ t, unitIntervalBridgeCovarianceKernel s t*unitIntervalPeriodicWave n b t
      ∂unitIntervalUniformReal) =
      (unitIntervalPeriodicWave n b s - unitIntervalPeriodicWave n b 0) /
        (unitIntervalPeriodicFrequency n)^2 := by
  cases b
  · simpa only [unitIntervalPeriodicWave_false,mul_zero,Real.cos_zero]
      using integral_bridgeKernel_mul_periodicCosine n hs
  · have hFreq : unitIntervalSineFrequency (2*n+1) = unitIntervalPeriodicFrequency n := by
      simp only [unitIntervalSineFrequency,unitIntervalPeriodicFrequency]
      push_cast
      ring
    have hZero : unitIntervalPeriodicWave n true 0 = 0 := by simp
    rw [hZero,sub_zero,unitIntervalPeriodicWave_true_eq_sineWave,← hFreq]
    exact integral_unitIntervalBridgeCovarianceKernel_mul_sineWave (2*n+1) hs

end NHBandPoisson
