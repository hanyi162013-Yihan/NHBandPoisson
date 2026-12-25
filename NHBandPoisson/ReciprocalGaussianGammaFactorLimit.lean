module

public import NHBandPoisson.ReciprocalGaussianGammaKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! After factoring off the leading exponential, each positive term
has an explicit limit at zero and a common pointwise majorant. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

private theorem integrableOn_fractionalGammaFactorIntegrand_zero (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t^(-1/4:ℝ)*Real.exp (-b^2*t)) (Ioi 0) := by
  simpa only [zero_mul,add_zero,Real.one_rpow,mul_one] using
    integrableOn_fractionalGammaFactorIntegrand (x:=(0:ℝ)) hb le_rfl

theorem reciprocalGaussianGammaFactor_zero {b : ℝ} (hb : 0 < b) :
    reciprocalGaussianGammaFactor b 0 = 1/(Real.sqrt Real.pi*Real.sqrt b) := by
  unfold reciprocalGaussianGammaFactor
  simp only [zero_mul,add_zero,Real.one_rpow,mul_one]
  have h : (∫ t in Ioi (0:ℝ), t^(-1/4:ℝ)*Real.exp (-b^2*t)) =
      (1/b^2)^(3/4:ℝ)*Real.Gamma (3/4) := by
    have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=(3/4:ℝ)) (by norm_num) (sq_pos_of_pos hb)
    convert he using 3 <;> norm_num [neg_mul]
  rw [h]
  have h₁ : 0 < b/(Real.sqrt Real.pi*Real.Gamma (3/4))*
      ((1/b^2)^(3/4:ℝ)*Real.Gamma (3/4)) := by positivity
  have h₂ : 0 < 1/(Real.sqrt Real.pi*Real.sqrt b) := by positivity
  apply Real.log_injOn_pos h₁ h₂
  simp (disch := positivity) only [Real.log_mul,Real.log_div,Real.log_pow,Real.log_rpow,Real.log_sqrt,Real.log_one]
  ring

theorem reciprocalGaussianGammaFactor_bounds {b x : ℝ} (hb : 0 < b) (hx : 0 ≤ x) :
    0 ≤ reciprocalGaussianGammaFactor b x ∧
      reciprocalGaussianGammaFactor b x ≤ 1/(Real.sqrt Real.pi*Real.sqrt b) := by
  rw [← reciprocalGaussianGammaFactor_zero hb]
  let c := b/(Real.sqrt Real.pi*Real.Gamma (3/4))
  let F (t : ℝ) := t^(-1/4:ℝ)*(1+x*t)^(-1/4:ℝ)*Real.exp (-b^2*t)
  let G (t : ℝ) := t^(-1/4:ℝ)*Real.exp (-b^2*t)
  have hc : 0 ≤ c := by unfold c; positivity
  have hFI : IntegrableOn F (Ioi 0) := integrableOn_fractionalGammaFactorIntegrand hb hx
  have hGI : IntegrableOn G (Ioi 0) := integrableOn_fractionalGammaFactorIntegrand_zero b hb
  have hJ (t : ℝ) (ht : 0 < t) : 0 ≤ F t ∧ F t ≤ G t := by
    have hD : 1 ≤ 1+x*t := le_add_of_nonneg_right (mul_nonneg hx ht.le)
    have hw := Real.rpow_le_one_of_one_le_of_nonpos hD (show (-1/4:ℝ) ≤ 0 by norm_num)
    exact ⟨by unfold F; positivity [zero_le_one.trans hD],
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) hw) (Real.exp_pos _).le⟩
  constructor
  · change 0 ≤ c*(∫ t in Ioi (0:ℝ), F t)
    apply mul_nonneg hc (integral_nonneg_of_ae ?_)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    exact (hJ t ht).1
  · have h := mul_le_mul_of_nonneg_left
      (setIntegral_mono_on hFI hGI measurableSet_Ioi fun t ht ↦ (hJ t ht).2) hc
    simpa only [reciprocalGaussianGammaFactor,zero_mul,add_zero,Real.one_rpow,mul_one,c,F,G] using h

theorem tendsto_reciprocalGaussianGammaFactor_nhdsGT_zero {b : ℝ} (hb : 0 < b) :
    Tendsto (reciprocalGaussianGammaFactor b) (𝓝[>] (0:ℝ)) (𝓝 (1/(Real.sqrt Real.pi*Real.sqrt b))) := by
  rw [← reciprocalGaussianGammaFactor_zero hb]
  let c := b/(Real.sqrt Real.pi*Real.Gamma (3/4))
  let F (x t : ℝ) := t^(-1/4:ℝ)*(1+x*t)^(-1/4:ℝ)*Real.exp (-b^2*t)
  let G (t : ℝ) := t^(-1/4:ℝ)*Real.exp (-b^2*t)
  have hGI : IntegrableOn G (Ioi 0) := integrableOn_fractionalGammaFactorIntegrand_zero b hb
  have hX : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  have hM : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), AEStronglyMeasurable (F x) (volume.restrict (Ioi 0)) :=
    hX.mono fun x hx ↦ (integrableOn_fractionalGammaFactorIntegrand hb hx.le).aestronglyMeasurable
  have hBound : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖F x t‖ ≤ G t := by
    filter_upwards [hX] with x hx
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
    have hD : 1 ≤ 1+x*t := le_add_of_nonneg_right (mul_nonneg hx.le ht.le)
    have hF : 0 ≤ F x t := mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _)
      (Real.rpow_nonneg (zero_le_one.trans hD) _)) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hF]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.rpow_nonneg ht.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num))) (Real.exp_pos _).le
  have hLim : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun x ↦ F x t) (𝓝[>] 0) (𝓝 (G t)) := by
    apply ae_of_all
    intro t
    have hC : ContinuousAt (fun x : ℝ ↦ 1+x*t) 0 := by fun_prop
    have hu := (hC.rpow_const (p:=(-1/4:ℝ)) (Or.inl (by simp))).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    have h := (hu.const_mul (t^(-1/4:ℝ))).mul_const (Real.exp (-b^2*t))
    simpa only [F,G,mul_zero,zero_mul,add_zero,Real.one_rpow,mul_one] using h
  have hZero : reciprocalGaussianGammaFactor b 0 = c*(∫ t in Ioi (0:ℝ), G t) := by
    simp only [reciprocalGaussianGammaFactor,c,G,zero_mul,add_zero,Real.one_rpow,mul_one]
  rw [hZero]
  exact (tendsto_integral_filter_of_dominated_convergence G hM hBound hGI hLim).const_mul c

end NHBandPoisson
