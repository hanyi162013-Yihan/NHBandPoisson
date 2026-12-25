module

public import NHBandPoisson.HolomorphicFractionalDiskMean
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The deterministic logarithmic disk count bound used in Proposition 18.4. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Real Set

namespace NHBandPoisson

/-- The exponential of twice the logarithmic root count is at most
the circle mean square of a normalized analytic determinant. -/
theorem crossover_exp_logCounting_le_circleAverage_sq {f : ℂ → ℂ} {R : ℝ}
    (hR : 0<R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h0 : f 0=1) :
    Real.exp (2*(∑ᶠ u, (MeromorphicOn.divisor f (closedBall 0 R) u:ℝ)*
        Real.log (R*‖u‖⁻¹))) ≤ circleAverage (fun z ↦ ‖f z‖^2) 0 R := by
  have hNZ : f 0≠0 := by simp [h0]
  have hf' : AnalyticOnNhd ℂ f (closedBall 0 |R|) := by
    simpa only [abs_of_pos hR] using hf
  have hCount := hf'.circleAverage_log_norm hR.ne' hNZ
  rw [abs_of_pos hR] at hCount
  simp only [zero_sub,norm_neg,h0,norm_one,Real.log_one,add_zero] at hCount
  have hMean := holomorphic_exp_log_circleAverage_le_circleAverage_rpow
    hR (by norm_num : (0:ℝ)<2) hf hNZ
  rw [hCount] at hMean
  simpa only [Real.rpow_two,mul_comm _ (2:ℝ)] using hMean

theorem crossover_logCounting_le_log_circleAverage_sq {f : ℂ → ℂ} {R : ℝ}
    (hR : 0<R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R)) (h0 : f 0=1) :
    2*(∑ᶠ u, (MeromorphicOn.divisor f (closedBall 0 R) u:ℝ)*
        Real.log (R*‖u‖⁻¹)) ≤ Real.log (circleAverage (fun z ↦ ‖f z‖^2) 0 R) := by
  have h := crossover_exp_logCounting_le_circleAverage_sq hR hf h0
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) h

/-- A circle mean-square bound controls the mean logarithmic count
without requiring integrability of the logarithm at an individual angle. -/
theorem crossover_integral_logCount_le_log_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ}
    (hf : AEStronglyMeasurable f μ) (hPos : 0≤ᵐ[μ] f) (hg : Integrable g μ)
    (hBound : ∀ᵐ x ∂μ, Real.exp (f x)≤g x) :
    (∫ x,f x ∂μ)≤Real.log (∫ x,g x ∂μ) := by
  have hfInt : Integrable f μ := hg.mono' hf (by
    filter_upwards [hPos,hBound] with x hx he
    rw [Real.norm_of_nonneg hx]
    linarith only [he,Real.add_one_le_exp (f x)])
  have heInt : Integrable (fun x ↦ Real.exp (f x)) μ :=
    hg.mono' (Real.continuous_exp.comp_aestronglyMeasurable hf) (by
      filter_upwards [hBound] with x hx
      rwa [Real.norm_of_nonneg (Real.exp_pos _).le])
  have hExp : Real.exp (∫ x,f x ∂μ)≤∫ x,g x ∂μ :=
    (convexOn_exp.map_integral_le Real.continuousOn_exp isClosed_univ
      (by simp) hfInt heInt).trans (integral_mono_ae heInt hg hBound)
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hExp

end NHBandPoisson
