module

public import NHBandPoisson.WeightedTraceMoment
public import NHBandPoisson.SiteMinorMomentEnvelopes

/-! Combining exponential second-moment bounds for the trace change
and the Gaussian weight gives a first-moment comparison. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_ofReal_abs_weighted_norm_pow_sub_exp_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (u v : Ω → ℂ) (f g : Ω → ℝ) {k : ℕ} (hk : 2≤k) (hk' : k≤4)
    (hu : Measurable u) (hv : Measurable v) (hf : Measurable f) (hg : Measurable g)
    (hg₀ : ∀ x, 0≤g x) (hg₁ : ∀ x, g x≤1)
    (E B M h : ℝ) (hE : 1≤E) (hB : 1≤B) (hM : 1≤M) (hh : 0≤h)
    (hExp : (∫⁻ x, ENNReal.ofReal (|f x-g x|^2) ∂μ)≤ENNReal.ofReal (E*Real.exp (-h)))
    (hDiff : (∫⁻ x, ENNReal.ofReal (‖u x-v x‖^2) ∂μ)≤ENNReal.ofReal (B*Real.exp (-h/8)))
    (hU : ∀ n : ℕ, 0<n → n≤8 → (∫⁻ x, ENNReal.ofReal (‖u x‖^n) ∂μ)≤ENNReal.ofReal M)
    (hV : ∀ n : ℕ, 0<n → n≤8 → (∫⁻ x, ENNReal.ofReal (‖v x‖^n) ∂μ)≤ENNReal.ofReal M) :
    (∫⁻ x, ENNReal.ofReal |f x*‖u x‖^k-g x*‖v x‖^k| ∂μ)≤
      ENNReal.ofReal ((E+8*B)*M*Real.exp (-h/16)) := by
  let p : ℝ := 1/2
  have h₁ : (∫⁻ x, ENNReal.ofReal (|f x-g x|^2) ∂μ)^p≤ENNReal.ofReal (E*Real.exp (-h/16)) := by
    refine (ENNReal.rpow_le_rpow hExp (by unfold p; norm_num)).trans
      ((ofReal_expEnvelope_root_le E (-h) hE).trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (zero_le_one.trans hE)
  have h₂ : (∫⁻ x, ENNReal.ofReal (‖u x‖^(k*2)) ∂μ)^p≤ENNReal.ofReal M := by
    refine (ENNReal.rpow_le_rpow (hU (k*2) (by omega) (by omega)) (by unfold p; norm_num)).trans ?_
    simpa only [p,zero_div,Real.exp_zero,mul_one] using ofReal_expEnvelope_root_le M 0 hM
  have h₃ : (∫⁻ x, ENNReal.ofReal (‖u x-v x‖^2) ∂μ)^p≤ENNReal.ofReal (B*Real.exp (-h/16)) := by
    refine (ENNReal.rpow_le_rpow hDiff (by unfold p; norm_num)).trans ?_
    simpa only [p,show (-h/8)/2= -h/16 by ring] using ofReal_expEnvelope_root_le B (-h/8) hB
  have h₄₀ : (∫⁻ x, ENNReal.ofReal (‖u x‖^((k-1)*2)) ∂μ)+
      (∫⁻ x, ENNReal.ofReal (‖v x‖^((k-1)*2)) ∂μ)≤ENNReal.ofReal (2*M) := by
    rw [two_mul,ENNReal.ofReal_add (zero_le_one.trans hM) (zero_le_one.trans hM)]
    exact add_le_add (hU _ (by omega) (by omega)) (hV _ (by omega) (by omega))
  have h₄ : ((∫⁻ x, ENNReal.ofReal (‖u x‖^((k-1)*2)) ∂μ)+
      (∫⁻ x, ENNReal.ofReal (‖v x‖^((k-1)*2)) ∂μ))^p≤ENNReal.ofReal (2*M) := by
    refine (ENNReal.rpow_le_rpow h₄₀ (by unfold p; norm_num)).trans ?_
    simpa only [p,zero_div,Real.exp_zero,mul_one] using ofReal_expEnvelope_root_le (2*M) 0 (by linarith)
  have hk₀ : (k:ℝ≥0∞)≤ENNReal.ofReal 4 := by
    rw [ENNReal.ofReal_ofNat]
    exact_mod_cast hk'
  refine (lintegral_ofReal_abs_weighted_norm_pow_sub_le μ u v f g k hu hv hf hg hg₀ hg₁).trans ?_
  refine (add_le_add (mul_le_mul' h₁ h₂) (mul_le_mul' hk₀ (mul_le_mul' h₃ h₄))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity : 0≤E*Real.exp (-h/16)),
    ← ENNReal.ofReal_mul (by positivity : 0≤B*Real.exp (-h/16)),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end NHBandPoisson
