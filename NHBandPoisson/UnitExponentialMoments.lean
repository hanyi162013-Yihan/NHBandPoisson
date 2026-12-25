module

public import NHBandPoisson.GaussianDirection
public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! Moments of the squared moduli underlying normalized complex directions. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal


namespace NHBandPoisson

instance isProbabilityMeasure_unitExp : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure zero_lt_one

theorem ae_unitExp_nonneg : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
  rw [ae_iff, show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; exact not_le]
  change (volume.withDensity (exponentialPDF 1)) (Iio 0) = _
  rw [withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

theorem real_unitExp_Ioi {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure 1).real (Ioi t) = Real.exp (-t) := by
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, ← cdf_eq_real, cdf_expMeasure_eq zero_lt_one,
    ite_eq_left ht]
  simp

theorem lintegral_unitExp_pow (k : ℕ) :
    (∫⁻ x : ℝ, ENNReal.ofReal (x ^ k) ∂expMeasure 1) = (k.factorial : ℝ≥0∞) := by
  change (∫⁻ x : ℝ, ENNReal.ofReal (x ^ k) ∂volume.withDensity (gammaPDF 1 1)) = _
  have hGamma (a : ℝ) : Measurable (gammaPDF a 1) :=
    ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal a 1)
  have hF : Measurable (fun x : ℝ ↦ ENNReal.ofReal (x ^ k)) :=
    ENNReal.measurable_ofReal.comp (measurable_id.pow_const k)
  rw [lintegral_withDensity_eq_lintegral_mul volume (hGamma 1) hF]
  have hP (x : ℝ) :
      gammaPDF 1 1 x * ENNReal.ofReal (x ^ k) = (k.factorial : ℝ≥0∞) * gammaPDF (k + 1) 1 x := by
    by_cases hx : 0 ≤ x
    · have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
      rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx]
      simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul,
        Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      congr 1
      field_simp
    · have hx' : x < 0 := lt_of_not_ge hx
      rw [gammaPDF_of_neg hx', gammaPDF_of_neg hx', zero_mul, mul_zero]
  change (∫⁻ x : ℝ, gammaPDF 1 1 x * ENNReal.ofReal (x ^ k)) = _

  simp_rw [hP]
  rw [lintegral_const_mul _ (hGamma (k + 1)), lintegral_gammaPDF_eq_one (by positivity) zero_lt_one,
    mul_one]

theorem integrable_unitExp_pow (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k) (expMeasure 1) := by
  refine ⟨(measurable_id.pow_const k).aestronglyMeasurable, ?_⟩
  have h := ae_unitExp_nonneg.mono fun x hx ↦ pow_nonneg hx k
  rw [hasFiniteIntegral_iff_ofReal h, lintegral_unitExp_pow]
  exact ENNReal.natCast_lt_top _

theorem integral_unitExp_pow (k : ℕ) : (∫ x : ℝ, x ^ k ∂expMeasure 1) = (k.factorial : ℝ) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_unitExp_nonneg.mono fun x hx ↦ pow_nonneg hx k)
    (integrable_unitExp_pow k).aestronglyMeasurable, lintegral_unitExp_pow, ENNReal.toReal_natCast]

end NHBandPoisson
