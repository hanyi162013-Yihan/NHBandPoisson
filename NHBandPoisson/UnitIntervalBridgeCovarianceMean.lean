module

public import NHBandPoisson.UnitIntervalBridgeCovarianceIntegral

/-! The covariance of a Brownian bridge with its time average is
one half of the pointwise variance. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

theorem integral_unitIntervalBridgeCovarianceKernel_slice {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ s, unitIntervalBridgeCovarianceKernel s t ∂unitIntervalUniformReal) = t*(1-t)/2 := by
  let K (s : ℝ) := unitIntervalBridgeCovarianceKernel s t
  have hK : Continuous K :=
    continuous_unitIntervalBridgeCovarianceKernel.comp (continuous_id.prodMk continuous_const)
  have hLo : (∫ s in 0..t, K s) = (1-t)*(t^2/2) := by
    have he : (∫ s in 0..t, K s) = ∫ s in 0..t, (1-t)*s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      change min s t-s*t = _
      rw [min_eq_left hs.2]
      ring
    rw [he,intervalIntegral.integral_const_mul,integral_id]
    ring
  have hHi : (∫ s in t..1, K s) = t*((1-t)^2/2) := by
    have he : (∫ s in t..1, K s) = ∫ s in t..1, t*(1-s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.2] at hs
      change min s t-s*t = _
      rw [min_eq_right hs.1]
      ring
    rw [he,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (f:=fun s : ℝ ↦ s) 1,integral_id]
    ring
  change (∫ s, K s ∂unitIntervalUniformReal) = _
  rw [unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals (hK.intervalIntegrable 0 t) (hK.intervalIntegrable t 1),
    hLo,hHi]
  ring

theorem integral_half_unitIntervalVarianceFactor :
    (∫ t, t*(1-t)/2 ∂unitIntervalUniformReal) = 1/12 := by
  have h := integral_unitIntervalBridgeVarianceFactor
  have hEq (t : ℝ) : t*(1-t)/2 = (1/2)*(t-t^2) := by ring
  simp_rw [hEq,integral_const_mul,h]
  norm_num

end NHBandPoisson
