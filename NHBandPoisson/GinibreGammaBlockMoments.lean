module

public import NHBandPoisson.GinibreWeightedExponentialMoments

/-! Gamma block masses have moments on their square-root scale,
uniformly in the block width. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_exp_centeredGamma_le {a t : ℝ} (ha : 0<a) (ht : |t|≤1/2) :
    (∫⁻ x,ENNReal.ofReal (Real.exp (t*(x-a))) ∂gammaMeasure a 1)≤
      ENNReal.ofReal (Real.exp (2*a*t^2)) := by
  have ht₁ : 0<1-t := by have := (le_abs_self t).trans ht; linarith
  have hμ : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (t*x))) :=
    ((measurable_id.const_mul t).exp).ennreal_ofReal
  have he (x : ℝ) : ENNReal.ofReal (Real.exp (t*(x-a)))=
      ENNReal.ofReal (Real.exp (-(t*a)))*ENNReal.ofReal (Real.exp (t*x)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _),← Real.exp_add,mul_sub,sub_eq_add_neg,add_comm]
  simp_rw [he]
  rw [lintegral_const_mul _ hμ]
  have h := lintegral_exp_neg_mul_realShapeGamma (a:=a) (r:=1) (u:=-t) ha zero_lt_one
    (by simpa only [sub_eq_add_neg] using ht₁)
  simp only [neg_neg,one_div,← sub_eq_add_neg] at h
  rw [h,← ENNReal.ofReal_mul (Real.exp_nonneg _),Real.rpow_def_of_pos (inv_pos.mpr ht₁),
    Real.log_inv,← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have H := (neg_le_abs (Real.log (1-t)+t)).trans (abs_log_one_sub_add_le_two_sq ht)
  have H' := mul_le_mul_of_nonneg_right H ha.le
  nlinarith only [H']

theorem lintegral_abs_pow_centeredGamma_le {a : ℝ} (ha : 1≤a) (m : ℕ) :
    let s := 2*Real.sqrt a
    (∫⁻ x,ENNReal.ofReal (|(x-a)/s|^m) ∂gammaMeasure a 1)≤
      (m.factorial:ℝ≥0∞)*(2*ENNReal.ofReal (Real.exp (1/2))) := by
  intro s
  let μ := gammaMeasure a 1
  let f (x : ℝ) := (x-a)/s
  have ha' : 0<a := zero_lt_one.trans_le ha
  have hS : 2≤s := by
    have H := Real.sqrt_le_sqrt ha
    rw [Real.sqrt_one] at H
    unfold s
    linarith
  have hs : 0<s := (by norm_num : (0:ℝ)<2).trans_le hS
  have hSmall : |s⁻¹|≤1/2 := by
    rw [abs_of_pos (inv_pos.mpr hs),← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hS
  have hExp : 2*a*s⁻¹^2=1/2 := by
    rw [inv_pow,show s^2=4*a by unfold s; norm_num [mul_pow,Real.sq_sqrt ha'.le]]
    field_simp
    norm_num
  have hf : Measurable f := (measurable_id.sub_const _).div_const _
  have hp : (∫⁻ x,ENNReal.ofReal (Real.exp (f x)) ∂μ)≤ENNReal.ofReal (Real.exp (1/2)) := by
    have H := lintegral_exp_centeredGamma_le ha' hSmall
    simpa only [f,div_eq_mul_inv,mul_comm s⁻¹,hExp] using H
  have hn : (∫⁻ x,ENNReal.ofReal (Real.exp (-f x)) ∂μ)≤ENNReal.ofReal (Real.exp (1/2)) := by
    have H := lintegral_exp_centeredGamma_le ha' (by simpa only [abs_neg] using hSmall : |-(s⁻¹)|≤1/2)
    simpa only [f,neg_mul,neg_sq,div_eq_mul_inv,mul_comm s⁻¹,hExp] using H
  have hExpAbs := lintegral_exp_abs_le_signed_sum μ hf 1
  simp only [one_mul,neg_one_mul] at hExpAbs
  exact (lintegral_pow_le_factorial_mul_lintegral_exp μ (continuous_abs.measurable.comp hf)
    (fun _ ↦ abs_nonneg _) m).trans
    (mul_le_mul' le_rfl ((hExpAbs.trans (add_le_add hp hn)).trans_eq (two_mul _).symm))

end NHBandPoisson
