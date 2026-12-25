module

public import NHBandPoisson.UnitIntervalInverseDiscrepancyLaw
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The squared Brownian bridge covariance kernel has integral
one ninetieth on the unit square. -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace NHBandPoisson

def unitIntervalBridgeCovarianceKernel (s t : ℝ) : ℝ :=
  min s t-s*t

theorem continuous_unitIntervalBridgeCovarianceKernel :
    Continuous (fun p : ℝ × ℝ ↦ unitIntervalBridgeCovarianceKernel p.1 p.2) :=
  (continuous_fst.min continuous_snd).sub (continuous_fst.mul continuous_snd)

theorem integral_unitIntervalBridgeVarianceFactor :
    (∫ t, (t-t^2:ℝ) ∂unitIntervalUniformReal) = 1/6 := by
  rw [unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
  have h₁ : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 := continuous_id.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ t^2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub h₁ h₂,integral_id,integral_pow]
  norm_num

theorem integral_sq_unitIntervalBridgeCovarianceKernel_slice {t : ℝ} (ht : t ∈ Icc 0 1) :
    (∫ s, unitIntervalBridgeCovarianceKernel s t ^ 2 ∂unitIntervalUniformReal) =
      t^2*(1-t)^2/3 := by
  let k (s : ℝ) := unitIntervalBridgeCovarianceKernel s t ^ 2
  have hk : Continuous k :=
    (continuous_unitIntervalBridgeCovarianceKernel.comp (continuous_id.prodMk continuous_const)).pow 2
  have hLo : (∫ s in 0..t, k s) = (1-t)^2*(t^3/3) := by
    have he : (∫ s in 0..t, k s) = ∫ s in 0..t, (1-t)^2*s^2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      change (min s t-s*t)^2 = _
      rw [min_eq_left hs.2]
      ring
    rw [he,intervalIntegral.integral_const_mul,integral_pow]
    ring
  have hHi : (∫ s in t..1, k s) = t^2*((1-t)^3/3) := by
    have he : (∫ s in t..1, k s) = ∫ s in t..1, t^2*(1-s)^2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.2] at hs
      change (min s t-s*t)^2 = _
      rw [min_eq_right hs.1]
      ring
    rw [he,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (f:=fun s : ℝ ↦ s^2) 1,integral_pow]
    ring
  change (∫ s, k s ∂unitIntervalUniformReal) = _
  rw [unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one),
    ← intervalIntegral.integral_add_adjacent_intervals (hk.intervalIntegrable 0 t) (hk.intervalIntegrable t 1),
    hLo,hHi]
  ring

theorem integral_sq_unitIntervalBridgeCovarianceKernel :
    (∫ t, ∫ s, unitIntervalBridgeCovarianceKernel s t ^ 2 ∂unitIntervalUniformReal ∂unitIntervalUniformReal) = 1/90 := by
  have hA : ∀ᵐ t ∂unitIntervalUniformReal, t ∈ Icc (0:ℝ) 1 := ae_restrict_mem measurableSet_Icc
  have hE : (fun t ↦ ∫ s, unitIntervalBridgeCovarianceKernel s t ^ 2 ∂unitIntervalUniformReal)
    =ᵐ[unitIntervalUniformReal] fun t ↦ t^2*(1-t)^2/3 :=
    hA.mono fun _ h ↦ integral_sq_unitIntervalBridgeCovarianceKernel_slice h
  rw [integral_congr_ae hE,unitIntervalUniformReal,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one)]
  have hP : (∫ t in (0:ℝ)..1, t^2*(1-t)^2/3) =
      (1/3:ℝ)*(∫ t in (0:ℝ)..1, t^2-2*t^3+t^4) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    ring
  have h₂ : IntervalIntegrable (fun t : ℝ ↦ t^2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable _ _
  have h₃ : IntervalIntegrable (fun t : ℝ ↦ 2*t^3) volume 0 1 :=
    ((continuous_id.pow 3).const_mul 2).intervalIntegrable _ _
  have h₄ : IntervalIntegrable (fun t : ℝ ↦ t^4) volume 0 1 := (continuous_id.pow 4).intervalIntegrable _ _
  rw [hP,intervalIntegral.integral_add (h₂.sub h₃) h₄,intervalIntegral.integral_sub h₂ h₃,
    intervalIntegral.integral_const_mul,integral_pow,integral_pow,integral_pow]
  norm_num

end NHBandPoisson
