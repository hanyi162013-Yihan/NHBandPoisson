module

public import NHBandPoisson.SpectralDiskCount

/-! An L¹ estimate for a difference of traces on a circle controls the
expected absolute difference of the corresponding counts. -/

@[expose] public section

open MeasureTheory Metric
open scoped Matrix ENNReal BigOperators

namespace NHBandPoisson

theorem abs_le_circleNormMean_of_circleIntegral_eq (f : ℂ → ℂ) (c : ℂ) {R a : ℝ} (hR : 0≤R)
    (h : circleIntegral f c R= -(2*(Real.pi:ℂ)*Complex.I)*(a:ℂ)) :
    |a|≤(R/(2*Real.pi))*(∫ θ in Set.Icc 0 (2*Real.pi), ‖f (circleMap c R θ)‖) := by
  have hK : ‖-(2*(Real.pi:ℂ)*Complex.I)‖=2*Real.pi := by
    simp [Real.norm_of_nonneg Real.pi_pos.le]
  have hCount : ‖circleIntegral f c R‖=(2*Real.pi)*|a| := by
    rw [h,norm_mul,hK,Complex.norm_real,Real.norm_eq_abs]
  have hNorm : ‖circleIntegral f c R‖ ≤ R*(∫ θ in Set.Icc 0 (2*Real.pi), ‖f (circleMap c R θ)‖) := by
    rw [circleIntegral_def_Icc]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [norm_smul,deriv_circleMap,norm_mul,Complex.norm_I,norm_circleMap_zero,abs_of_nonneg hR,mul_one]
    rw [integral_const_mul]
  rw [hCount] at hNorm
  calc
    _ ≤ (R*(∫ θ in Set.Icc 0 (2*Real.pi), ‖f (circleMap c R θ)‖))/(2*Real.pi) :=
      (le_div_iff₀ Real.two_pi_pos).mpr (by rwa [mul_comm])
    _ = _ := by ring

theorem lintegral_ofReal_abs_le_of_circleIntegral_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (f : Ω × ℂ → ℂ) (hf : Measurable f) (a : Ω → ℝ) (c : ℂ)
    {R C : ℝ} (hR : 0≤R) (hC : 0≤C)
    (hCount : ∀ᵐ ω ∂μ, CircleIntegrable (fun z ↦ f (ω,z)) c R ∧
      circleIntegral (fun z ↦ f (ω,z)) c R= -(2*(Real.pi:ℂ)*Complex.I)*(a ω:ℂ))
    (hTrace : ∀ z∈sphere c R, (∫⁻ ω, ENNReal.ofReal ‖f (ω,z)‖ ∂μ)≤ENNReal.ofReal C) :
    (∫⁻ ω, ENNReal.ofReal |a ω| ∂μ)≤ENNReal.ofReal (R*C) := by
  let S := Set.Icc (0:ℝ) (2*Real.pi)
  let ν := (volume : Measure ℝ).restrict S
  let g (p : Ω × ℝ) := ‖f (p.1,circleMap c R p.2)‖
  have hG : Measurable g := (hf.comp (measurable_fst.prodMk ((continuous_circleMap c R).measurable.comp measurable_snd))).norm
  let F (ω : Ω) (θ : ℝ) := ENNReal.ofReal (g (ω,θ))
  have hF : Measurable (fun p : Ω × ℝ ↦ F p.1 p.2) := ENNReal.measurable_ofReal.comp hG
  let b := R/(2*Real.pi)
  have hb : 0≤b := div_nonneg hR Real.two_pi_pos.le
  calc
    _ ≤ ∫⁻ ω, ENNReal.ofReal b*(∫⁻ θ, F ω θ ∂ν) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hCount] with ω hω
      have h := abs_le_circleNormMean_of_circleIntegral_eq (fun z ↦ f (ω,z)) c hR hω.2
      have hInt : Integrable (fun θ ↦ g (ω,θ)) ν := by
        have hI : IntervalIntegrable (fun θ ↦ g (ω,θ)) volume 0 (2*Real.pi) := hω.1.norm
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le] at hI
        exact hI
      refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
      rw [ENNReal.ofReal_mul hb,ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ fun _ ↦ norm_nonneg _)]
    _ = ENNReal.ofReal b*(∫⁻ θ, ∫⁻ ω, F ω θ ∂μ ∂ν) := by
      rw [lintegral_const_mul _ hF.lintegral_prod_right',lintegral_lintegral_swap hF.aemeasurable]
    _ ≤ ENNReal.ofReal b*(∫⁻ _ : ℝ, ENNReal.ofReal C ∂ν) := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
      exact hTrace (circleMap c R θ) (circleMap_mem_sphere c hR θ)
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ]
      have hV : (volume : Measure ℝ) S=ENNReal.ofReal (2*Real.pi) := by
        unfold S
        rw [Real.volume_Icc,sub_zero]
      rw [hV,← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul hb]
      congr 1
      unfold b
      field_simp [Real.pi_ne_zero]

end NHBandPoisson
