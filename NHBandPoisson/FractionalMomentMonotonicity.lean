module

public import NHBandPoisson.OpenGapBondMoment
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! On a probability space, fractional moments at smaller powers
inherit the corresponding power of a larger-moment bound. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_fractionalPower_le_of_probability {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (hf : Measurable f)
    {a : ℝ} (ha : 0<a) (ha' : a≤1) :
    (∫⁻ x, (f x)^a ∂μ)≤(∫⁻ x, f x ∂μ)^a := by
  rcases eq_or_lt_of_le ha' with he | hlt
  · subst a
    simp
  have hC : a⁻¹.HolderConjugate ((1-a)⁻¹) := Real.holderConjugate_iff.mpr
    ⟨(one_lt_inv₀ ha).mpr hlt,by simp⟩
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hC
    (hf.pow_const a).aemeasurable (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  have hEq (x : X) : ((f x)^a)^a⁻¹=f x := by
    rw [← ENNReal.rpow_mul,mul_inv_cancel₀ ha.ne',ENNReal.rpow_one]
  simpa only [Pi.mul_apply,mul_one,hEq,ENNReal.one_rpow,lintegral_const,measure_univ,inv_inv,div_eq_mul_inv,
    one_mul] using hH

theorem lintegral_squareMassPower_le_largerPower {X I J : Type*} [MeasurableSpace X]
    [Fintype I] [Fintype J] (μ : Measure X) [IsProbabilityMeasure μ] (F : X → Matrix I J ℂ) (hF : Measurable F)
    {p q : ℝ} (hp : 0<p) (hpq : p≤q) :
    (∫⁻ x, squareMassPower p (F x) ∂μ)≤
      (∫⁻ x, squareMassPower q (F x) ∂μ)^(p/q) := by
  have hq : 0<q := hp.trans_le hpq
  have ht : 0<p/q := div_pos hp hq
  have ht' : p/q≤1 := div_le_one_of_le₀ hpq hq.le
  have he (A : Matrix I J ℂ) : squareMassPower p A=(squareMassPower q A)^(p/q) := by
    unfold squareMassPower
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (matrixSquareMass_nonneg A) _) ht.le,
      ← Real.rpow_mul (matrixSquareMass_nonneg A),show q*(p/q)=p by field_simp [hq.ne']]
  simp_rw [he]
  exact lintegral_fractionalPower_le_of_probability μ _ ((measurable_squareMassPower q).comp hF) ht ht'

end NHBandPoisson
