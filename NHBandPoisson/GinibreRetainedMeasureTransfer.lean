module

public import NHBandPoisson.GinibreFrameQuadraticTransferTail
public import Mathlib.MeasureTheory.Measure.Prod

/-! Moment transfer under the absolute angular likelihood and from the
marginals of a product of retained reference measures. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

theorem lintegral_ginibre_withDensity_le (μ : Measure Ω) (d f : Ω → ℝ≥0∞)
    (hd : Measurable d) (hf : Measurable f) :
    (∫⁻ x, f x ∂μ.withDensity d)≤(∫⁻ x, d x^2 ∂μ)^(1/2:ℝ)*(∫⁻ x, f x^2 ∂μ)^(1/2:ℝ) := by
  rw [lintegral_withDensity_eq_lintegral_mul _ hd hf]
  exact ginibreLIntegral_mul_le_sq μ hd.aemeasurable hf.aemeasurable

theorem ginibre_withDensity_apply_le (μ : Measure Ω) (d : Ω → ℝ≥0∞) (hd : Measurable d)
    {S : Set Ω} (hS : MeasurableSet S) :
    (μ.withDensity d) S≤(∫⁻ x, d x^2 ∂μ)^(1/2:ℝ)*(μ S)^(1/2:ℝ) := by
  rw [withDensity_apply _ hS]
  have h := ginibreLIntegral_mul_le_sq (μ.restrict S) hd.aemeasurable
    (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  simp only [mul_one,one_pow,lintegral_const,Measure.restrict_apply_univ,one_mul] at h
  exact h.trans (mul_le_mul' (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _) (by norm_num)) le_rfl)

theorem lintegral_pow_ginibre_withDensity_le (μ : Measure Ω) (d : Ω → ℝ≥0∞) (f : Ω → ℝ)
    (hd : Measurable d) (hf : Measurable f) (hf₀ : ∀ x, 0≤f x) (p : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((f x)^p) ∂μ.withDensity d)≤
      (∫⁻ x, d x^2 ∂μ)^(1/2:ℝ)*(∫⁻ x, ENNReal.ofReal ((f x)^(2*p)) ∂μ)^(1/2:ℝ) := by
  have h := lintegral_ginibre_withDensity_le μ d (fun x ↦ ENNReal.ofReal ((f x)^p)) hd
    (hf.pow_const _).ennreal_ofReal
  have hEq (x : Ω) : ENNReal.ofReal ((f x)^p)^2=ENNReal.ofReal ((f x)^(2*p)) := by
    rw [← ENNReal.ofReal_pow (pow_nonneg (hf₀ x) _),← pow_mul,Nat.mul_comm p 2]
  simpa only [hEq] using h

theorem lintegral_exp_ginibre_withDensity_le (μ : Measure Ω) (d : Ω → ℝ≥0∞) (f : Ω → ℝ)
    (hd : Measurable d) (hf : Measurable f) (a : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (a*f x)) ∂μ.withDensity d)≤
      (∫⁻ x, d x^2 ∂μ)^(1/2:ℝ)*(∫⁻ x, ENNReal.ofReal (Real.exp ((2*a)*f x)) ∂μ)^(1/2:ℝ) := by
  have h := lintegral_ginibre_withDensity_le μ d (fun x ↦ ENNReal.ofReal (Real.exp (a*f x))) hd
    (Real.measurable_exp.comp (hf.const_mul a)).ennreal_ofReal
  have hEq (x : Ω) : ENNReal.ofReal (Real.exp (a*f x))^2=ENNReal.ofReal (Real.exp ((2*a)*f x)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_nonneg _),← Real.exp_nat_mul]
    norm_num
    rw [mul_assoc]
  simpa only [hEq] using h

theorem lintegral_fst_ginibre_prod_le (μ : Measure Ω) (ν : Measure X) [SFinite ν]
    (hν : ν Set.univ≤1) (f : Ω → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Ω×X, f x.1 ∂μ.prod ν)≤∫⁻ x, f x ∂μ := by
  have hm : Measurable (fun x : Ω×X ↦ f x.1) := hf.comp measurable_fst
  rw [lintegral_prod _ hm.aemeasurable]
  simp only [lintegral_const]
  exact lintegral_mono fun x ↦ mul_le_of_le_one_right' hν

theorem lintegral_snd_ginibre_prod_le (μ : Measure Ω) [SFinite μ] (ν : Measure X) [SFinite ν]
    (hμ : μ Set.univ≤1) (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x : Ω×X, f x.2 ∂μ.prod ν)≤∫⁻ x, f x ∂ν := by
  have hm : Measurable (fun x : Ω×X ↦ f x.2) := hf.comp measurable_snd
  rw [lintegral_prod_symm _ hm.aemeasurable]
  simp only [lintegral_const]
  exact lintegral_mono fun x ↦ mul_le_of_le_one_right' hμ

end NHBandPoisson
