module

public import NHBandPoisson.CompanionDirectionalIntegral

/-! Averaging the Jensen term over the directions of the secants. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

private theorem ofReal_circleAverage_le_lintegral {f : ℂ → ℝ} {x : ℂ} {r : ℝ}
    (hf : CircleIntegrable f x r) :
    ENNReal.ofReal (Real.circleAverage f x r) ≤
      ENNReal.ofReal ((2*Real.pi)⁻¹) * ∫⁻ t in Ioc 0 (2*Real.pi), ENNReal.ofReal (f (circleMap x r t)) := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let L (θ : ℝ) := f (circleMap x r θ)
  have hPi : 0<2*Real.pi := by positivity
  have hL : Integrable L ν := hf.1
  have hPos : Integrable (fun θ ↦ max (L θ) 0) ν := hL.pos_part
  rw [Real.circleAverage_def,smul_eq_mul,intervalIntegral.integral_of_le hPi.le,
    ENNReal.ofReal_mul (inv_nonneg.mpr hPi.le)]
  apply mul_le_mul_of_nonneg_left _ zero_le
  calc
    ENNReal.ofReal (∫ θ, L θ ∂ν) ≤ ENNReal.ofReal (∫ θ, max (L θ) 0 ∂ν) :=
      ENNReal.ofReal_le_ofReal (integral_mono hL hPos (fun _ ↦ le_max_left _ _))
    _ = _ := by
      rw [ofReal_integral_eq_lintegral_ofReal hPos (Eventually.of_forall fun _ ↦ le_max_right _ _)]
      apply lintegral_congr
      intro θ
      change ENNReal.ofReal (max (L θ) 0)=ENNReal.ofReal (L θ)
      by_cases h : 0≤L θ
      · rw [max_eq_left h]
      · rw [max_eq_right (le_of_not_ge h),ENNReal.ofReal_zero,ENNReal.ofReal_of_nonpos (le_of_not_ge h)]

set_option maxHeartbeats 900000 in
theorem lintegral_circleAverage_companionLog_le {f : ℂ → ℂ} (hf : Measurable f) (hM : Meromorphic f)
    (s : Set ℂ) (hs : s.Finite) (c : ℂ) {R T ρ : ℝ} (hρ : 0<ρ) (hRT : R+ρ≤T)
    (hGood : ∀ z∈ball c T, z∉s → AnalyticAt ℂ f z ∧ deriv f z≠0) :
    (∫⁻ x in ball c R, ENNReal.ofReal
      (Real.circleAverage (fun w ↦ Real.log ‖normalizedMeromorphicCompanion f x w‖) x ρ))≤
      ENNReal.ofReal ρ*∫⁻ z in ball c T, logarithmicDerivativeSize f z := by
  let μ := (volume : Measure ℂ).restrict (ball c R)
  let ν := (volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi))
  let L (p : ℂ × ℂ) := ENNReal.ofReal
    (Real.log ‖normalizedMeromorphicCompanion f p.1 (p.1+p.2)‖)
  let Warp (p : ℂ × ℝ) := (p.1,circleMap 0 ρ p.2)
  let Q (x : ℂ) (θ : ℝ) := L (Warp (x,θ))
  let a := ENNReal.ofReal ((2*Real.pi)⁻¹)
  let B : ℝ≥0∞ := ENNReal.ofReal ρ*∫⁻ z in ball c T, logarithmicDerivativeSize f z
  have hPi : 0<2*Real.pi := by positivity
  have hc : Measurable (circleMap 0 ρ) := (continuous_circleMap 0 ρ).measurable
  have hC : Measurable (fun p : ℂ × ℝ ↦ circleMap 0 ρ p.2) := by
    change Measurable (circleMap 0 ρ ∘ (Prod.snd : ℂ × ℝ → ℝ))
    exact hc.comp measurable_snd
  have hWarp : Measurable Warp := measurable_fst.prodMk hC
  have hL : Measurable L := measurable_companionLogPositive hf
  have hQ : Measurable (Function.uncurry Q) := by
    change Measurable (L ∘ Warp)
    exact hL.comp hWarp
  have hQi : Measurable (fun x ↦ ∫⁻ θ, Q x θ ∂ν) := hQ.lintegral_prod_right
  have hS : ∀ᵐ x : ℂ ∂volume, x∉s := by
    rw [ae_iff]
    push Not
    exact hs.measure_zero volume
  have hPoint : ∀ᵐ x ∂μ, ENNReal.ofReal
      (Real.circleAverage (fun w ↦ Real.log ‖normalizedMeromorphicCompanion f x w‖) x ρ)≤
      a*∫⁻ θ, Q x θ ∂ν := by
    filter_upwards [ae_restrict_of_ae hS,ae_restrict_mem measurableSet_ball] with x hxS hxR
    have hxT : x∈ball c T := ball_subset_ball (by linarith) hxR
    have hMA := meromorphic_normalizedMeromorphicCompanion hM (hGood x hxT hxS).1
    have hCI : CircleIntegrable (fun w ↦ Real.log ‖normalizedMeromorphicCompanion f x w‖) x ρ :=
      MeromorphicOn.circleIntegrable_log_norm (fun y _ ↦ hMA y)
    refine (ofReal_circleAverage_le_lintegral hCI).trans_eq ?_
    apply congrArg (a * ·)
    apply lintegral_congr
    intro θ
    have he : circleMap x ρ θ=x+circleMap 0 ρ θ := by simp [circleMap]
    simp only [Q,L,Warp,he]
  change (∫⁻ x, _ ∂μ)≤B
  calc
    _ ≤ ∫⁻ x, a*∫⁻ θ, Q x θ ∂ν ∂μ := lintegral_mono_ae hPoint
    _ = a*(∫⁻ θ, ∫⁻ x, Q x θ ∂μ ∂ν) := by
      rw [lintegral_const_mul _ hQi]
      exact congrArg _ (lintegral_lintegral_swap hQ.aemeasurable)
    _ ≤ a*(∫⁻ θ, B ∂ν) := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply lintegral_mono
      intro θ
      have hn : ‖circleMap 0 ρ θ‖=ρ := by rw [norm_circleMap_zero,abs_of_pos hρ]
      have hn₀ : circleMap 0 ρ θ≠0 := by
        intro h
        rw [h,norm_zero] at hn
        exact hρ.ne' hn.symm
      have hBound : R+‖circleMap 0 ρ θ‖≤T := by rw [hn]; exact hRT
      have h := lintegral_companionLogPositive_le (f := f) (c := c) s hs hn₀ hBound hGood
      rw [hn] at h
      exact h
    _ = B := by
      have he : ν Set.univ=ENNReal.ofReal (2*Real.pi) := by
        rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
      rw [lintegral_const,he]
      calc
        a*(B*ENNReal.ofReal (2*Real.pi)) = (a*ENNReal.ofReal (2*Real.pi))*B := by ac_rfl
        _ = B := by
          unfold a
          rw [← ENNReal.ofReal_mul (by positivity),inv_mul_cancel₀ hPi.ne',ENNReal.ofReal_one,one_mul]

end NHBandPoisson
