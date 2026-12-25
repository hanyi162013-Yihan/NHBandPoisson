module

public import NHBandPoisson.GinibreTriangularGaussianSandwich
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The Cayley normalization uses one real and several complex radial
integrals. A positive Gamma mixture evaluates both. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace NHBandPoisson

private theorem lintegral_ginibreGammaLaplace {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    (∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t^(p-1)*Real.exp (-b*t))) =
      ENNReal.ofReal (b^(-p)*Real.Gamma p) := by
  have hi : IntegrableOn (fun t : ℝ ↦ t^(p-1)*Real.exp (-b*t)) (Ioi 0) := by
    simpa only [Real.rpow_one,neg_mul] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s:=p-1) (p:=1) (by linarith) one_pos hb)
  have ha : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioi 0), 0 ≤ t^(p-1)*Real.exp (-b*t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hi ha]
  rw [show (∫ t : ℝ in Ioi 0, t^(p-1)*Real.exp (-b*t)) =
    (1/b)^p*Real.Gamma p from by
      simpa only [neg_mul] using Real.integral_rpow_mul_exp_neg_mul_Ioi hp hb]
  rw [one_div,Real.inv_rpow hb.le,Real.rpow_neg hb.le]

theorem lintegral_ginibreCayleyRadial_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] (Q : X → ℝ) (hQ : Measurable Q) (hQ₀ : ∀ x, 0 ≤ Q x)
    {d C p : ℝ} (hC : 0 ≤ C) (hp : 0 < p) (hpd : d < p)
    (hGaussian : ∀ t : ℝ, 0 < t →
      (∫⁻ x, ENNReal.ofReal (Real.exp (-t*Q x)) ∂μ) = ENNReal.ofReal (C*t^(-d))) :
    (∫⁻ x, ENNReal.ofReal ((1+Q x)^(-p)) ∂μ) =
      ENNReal.ofReal (C*Real.Gamma (p-d)/Real.Gamma p) := by
  let V := (volume : Measure ℝ).restrict (Ioi 0)
  let B (x : X) (t : ℝ) := ENNReal.ofReal (t^(p-1)*Real.exp (-(1+Q x)*t))
  let a := (Real.Gamma p)⁻¹
  have ha : 0 ≤ a := inv_nonneg.mpr (Real.Gamma_pos_of_pos hp).le
  have hPos (x : X) : 0 < 1+Q x := zero_lt_one.trans_le (le_add_of_nonneg_right (hQ₀ x))
  have hPoint (x : X) : ENNReal.ofReal ((1+Q x)^(-p)) = ENNReal.ofReal a * ∫⁻ t, B x t ∂V := by
    change _ = ENNReal.ofReal a*(∫⁻ t : ℝ in Ioi 0,
      ENNReal.ofReal (t^(p-1)*Real.exp (-(1+Q x)*t)))
    rw [lintegral_ginibreGammaLaplace hp (hPos x),← ENNReal.ofReal_mul ha]
    unfold a
    rw [mul_left_comm,(inv_mul_cancel₀ (Real.Gamma_pos_of_pos hp).ne'),mul_one]
  have hB : Measurable (fun y : X × ℝ ↦ B y.1 y.2) := by
    have h : Measurable (fun y : X × ℝ ↦ Q y.1) := hQ.comp measurable_fst
    unfold B
    fun_prop
  simp_rw [hPoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (μ:=μ) (ν:=V) (f:=B) hB.aemeasurable]
  have hInner (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) :
      (∫⁻ x, B x t ∂μ)= ENNReal.ofReal C*ENNReal.ofReal (t^(p-d-1)*Real.exp (-t)) := by
    have ht₀ : 0 < t := ht
    let f (x : X) := ENNReal.ofReal (Real.exp (-t*Q x))
    have hf : Measurable f := by unfold f; fun_prop
    have h (x : X) : B x t = ENNReal.ofReal (t^(p-1)*Real.exp (-t))*f x := by
      unfold B f
      rw [← ENNReal.ofReal_mul (by positivity),show -(1+Q x)*t = -t+(-t*Q x) by ring,
        Real.exp_add,mul_assoc]
    simp_rw [h]
    rw [lintegral_const_mul _ hf,show (∫⁻ x, f x ∂μ)=_ from hGaussian t ht₀,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hC]
    congr 1
    rw [show t^(p-1)*Real.exp (-t)*(C*t^(-d))=C*(t^(p-1)*t^(-d)*Real.exp (-t)) by ring,
      ← Real.rpow_add ht₀]
    rw [show p-1+ -d=p-d-1 by ring]
  have hE : (∫⁻ t, ∫⁻ x, B x t ∂μ ∂V)=
      ∫⁻ t, ENNReal.ofReal C*ENNReal.ofReal (t^(p-d-1)*Real.exp (-t)) ∂V := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hInner t ht
  rw [hE,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hL : (∫⁻ t, ENNReal.ofReal (t^(p-d-1)*Real.exp (-t)) ∂V)=
      ENNReal.ofReal (Real.Gamma (p-d)) := by
    simpa only [V,neg_mul,one_mul,Real.one_rpow] using
      lintegral_ginibreGammaLaplace (p:=p-d) (b:=1) (sub_pos.mpr hpd) one_pos
  rw [hL,← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul ha]
  congr 1
  unfold a
  ring

end NHBandPoisson
