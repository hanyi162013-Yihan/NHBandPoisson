module

public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Gamma laws with any positive real shape have exact integer
moments and an exact Laplace transform. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem measurable_gammaPDF_ofReal (a r : ℝ) : Measurable (gammaPDF a r) :=
  ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a r)

theorem ae_realShapeGamma_nonneg (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x := by
  rw [ae_iff]
  have he : {x : ℝ | ¬0 ≤ x} = Iio 0 := by
    ext x
    exact not_le
  rw [he]
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_gammaPDF_of_nonpos le_rfl

theorem lintegral_realShapeGamma_pow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    (∫⁻ x, ENNReal.ofReal (x^k) ∂gammaMeasure a r) =
      ENNReal.ofReal (Real.Gamma (a+k)/(Real.Gamma a*r^k)) := by
  let C := Real.Gamma (a+k)/(Real.Gamma a*r^k)
  have ha' : 0 < a+(k:ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
  have hC : 0 ≤ C := div_nonneg (Real.Gamma_pos_of_pos ha').le
    (mul_nonneg (Real.Gamma_pos_of_pos ha).le (pow_nonneg hr.le _))
  have hPow : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x^k)) := (measurable_id.pow_const k).ennreal_ofReal
  rw [gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF_ofReal _ _) hPow]
  change (∫⁻ x, gammaPDF a r x * ENNReal.ofReal (x^k)) = ENNReal.ofReal C
  have hEq : ∀ᵐ x : ℝ ∂volume,
      gammaPDF a r x*ENNReal.ofReal (x^k) = ENNReal.ofReal C * gammaPDF (a+k) r x := by
    have hz : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hz] with x hx
    rcases lt_or_gt_of_ne hx with hx₀ | hx₀
    · rw [gammaPDF_of_neg hx₀, gammaPDF_of_neg hx₀, zero_mul, mul_zero]
    · rw [gammaPDF_of_nonneg hx₀.le, gammaPDF_of_nonneg hx₀.le,
        ← ENNReal.ofReal_mul (by positivity [Real.Gamma_pos_of_pos ha]), ← ENNReal.ofReal_mul hC]
      apply congrArg ENNReal.ofReal
      have he : x^(a+(k:ℝ)-1) = x^(a-1)*x^k := by
        rw [show a+(k:ℝ)-1 = (a-1)+(k:ℝ) by ring, Real.rpow_add hx₀, Real.rpow_natCast]
      rw [he,Real.rpow_add hr,Real.rpow_natCast]
      unfold C
      field_simp [(Real.Gamma_pos_of_pos ha).ne',(Real.Gamma_pos_of_pos ha').ne',hr.ne'] <;> ring
  rw [lintegral_congr_ae hEq, lintegral_const_mul _ (measurable_gammaPDF_ofReal _ _),
    lintegral_gammaPDF_eq_one ha' hr,mul_one]

theorem integrable_realShapeGamma_pow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x^k) (gammaMeasure a r) := by
  have h : ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x^k :=
    (ae_realShapeGamma_nonneg a r).mono fun x hx ↦ pow_nonneg hx _
  refine ⟨(measurable_id.pow_const k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal h, lintegral_realShapeGamma_pow ha hr]
  exact ENNReal.ofReal_lt_top

theorem integral_realShapeGamma_pow {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    (∫ x, x^k ∂gammaMeasure a r) = Real.Gamma (a+k)/(Real.Gamma a*r^k) := by
  have h : ∀ᵐ x ∂gammaMeasure a r, 0 ≤ x^k :=
    (ae_realShapeGamma_nonneg a r).mono fun x hx ↦ pow_nonneg hx _
  rw [integral_eq_lintegral_of_nonneg_ae h (integrable_realShapeGamma_pow ha hr k).aestronglyMeasurable,
    lintegral_realShapeGamma_pow ha hr, ENNReal.toReal_ofReal (by positivity [Real.Gamma_pos_of_pos ha])]

theorem lintegral_exp_neg_mul_realShapeGamma {a r u : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hr' : 0 < r+u) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-u*x)) ∂gammaMeasure a r) =
      ENNReal.ofReal ((r/(r+u))^a) := by
  let C := (r/(r+u))^a
  let E (x : ℝ) := Real.exp (-u*x)
  have hC : 0 ≤ C := (Real.rpow_pos_of_pos (div_pos hr hr') _).le
  have hE : Measurable E := Real.continuous_exp.measurable.comp (measurable_id.const_mul _)
  have he (x : ℝ) : gammaPDF a r x * ENNReal.ofReal (E x) =
      ENNReal.ofReal C * gammaPDF a (r+u) x := by
    rcases lt_or_ge x 0 with hx | hx
    · rw [gammaPDF_of_neg hx,gammaPDF_of_neg hx,zero_mul,mul_zero]
    · rw [gammaPDF_of_nonneg hx,gammaPDF_of_nonneg hx,
        ← ENNReal.ofReal_mul (by positivity [Real.Gamma_pos_of_pos ha]), ← ENNReal.ofReal_mul hC]
      apply congrArg ENNReal.ofReal
      change (r^a/Real.Gamma a*x^(a-1)*Real.exp (-(r*x)))*Real.exp (-u*x) =
        (r/(r+u))^a*((r+u)^a/Real.Gamma a*x^(a-1)*Real.exp (-((r+u)*x)))
      rw [Real.div_rpow hr.le hr'.le]
      have hExp : Real.exp (-(r*x))*Real.exp (-u*x) = Real.exp (-((r+u)*x)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_assoc, hExp]
      field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.rpow_pos_of_pos hr' a).ne']
  rw [gammaMeasure,lintegral_withDensity_eq_lintegral_mul _ (measurable_gammaPDF_ofReal _ _) hE.ennreal_ofReal]
  change (∫⁻ x, gammaPDF a r x * ENNReal.ofReal (E x)) = _
  simp_rw [he,lintegral_const_mul _ (measurable_gammaPDF_ofReal _ _),lintegral_gammaPDF_eq_one ha hr',mul_one]
  rfl

theorem integral_exp_neg_mul_realShapeGamma {a r u : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hu : 0 ≤ u) :
    (∫ x, Real.exp (-u*x) ∂gammaMeasure a r) = (r/(r+u))^a := by
  have hr' : 0 < r+u := add_pos_of_pos_of_nonneg hr hu
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (by fun_prop),
    lintegral_exp_neg_mul_realShapeGamma ha hr hr',ENNReal.toReal_ofReal (by positivity)]

theorem integral_realShapeGamma_pow_succ {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (k : ℕ) :
    (∫ x, x^(k+1) ∂gammaMeasure a r) =
      ((a+(k:ℝ))/r)*(∫ x, x^k ∂gammaMeasure a r) := by
  have h : 0 < a+(k:ℝ) := add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg _)
  rw [integral_realShapeGamma_pow ha hr, integral_realShapeGamma_pow ha hr,
    Nat.cast_add,Nat.cast_one, ← add_assoc, Real.Gamma_add_one h.ne',pow_succ]
  field_simp [(Real.Gamma_pos_of_pos ha).ne',hr.ne'] <;> ring

theorem integral_realShapeGamma_one_two_three {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) :
    let μ := gammaMeasure a θ⁻¹
    (∫ x, x ∂μ) = a*θ ∧
      (∫ x, x^2 ∂μ) = a*(a+1)*θ^2 ∧
      (∫ x, x^3 ∂μ) = a*(a+1)*(a+2)*θ^3 := by
  intro μ
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure ha (inv_pos.mpr hθ)
  have h₁ : (∫ x, x ∂μ) = a*θ := by
    have h := integral_realShapeGamma_pow_succ ha (inv_pos.mpr hθ) 0
    change (∫ x, x^(0+1:ℕ) ∂μ) = _ at h
    simpa [pow_one, div_eq_mul_inv] using h
  have h₂ : (∫ x, x^2 ∂μ) = a*(a+1)*θ^2 := by
    have h := integral_realShapeGamma_pow_succ ha (inv_pos.mpr hθ) 1
    change (∫ x, x^2 ∂μ) = ((a+((1:ℕ):ℝ))/θ⁻¹)*(∫ x, x^1 ∂μ) at h
    simp only [Nat.cast_one,pow_one,h₁] at h
    rw [h]
    simp only [div_eq_mul_inv,inv_inv]
    ring
  have h₃ : (∫ x, x^3 ∂μ) = a*(a+1)*(a+2)*θ^3 := by
    have h := integral_realShapeGamma_pow_succ ha (inv_pos.mpr hθ) 2
    change (∫ x, x^3 ∂μ) = ((a+((2:ℕ):ℝ))/θ⁻¹)*(∫ x, x^2 ∂μ) at h
    rw [Nat.cast_ofNat,h₂] at h
    rw [h]
    simp only [div_eq_mul_inv,inv_inv]
    ring
  exact ⟨h₁,h₂,h₃⟩

end NHBandPoisson
