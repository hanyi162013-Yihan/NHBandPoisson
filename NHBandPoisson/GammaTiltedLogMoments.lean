module

public import NHBandPoisson.GammaEntropyMoment
public import NHBandPoisson.UnitExponentialSecondLogRecurrence

/-! A natural-shape unit-rate gamma law is a power tilt of the
unit exponential law. This gives first and second logarithmic moments. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace NHBandPoisson

def gammaNatShapeWeight (n : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ((n.factorial : ℕ) : ℝ≥0∞)⁻¹ * ENNReal.ofReal (x ^ n)

theorem measurable_gammaNatShapeWeight (n : ℕ) : Measurable (gammaNatShapeWeight n) :=
  measurable_const.mul (ENNReal.measurable_ofReal.comp (measurable_id.pow_const n))

theorem gammaNatShapeWeight_lt_top (n : ℕ) (x : ℝ) : gammaNatShapeWeight n x < ⊤ := by
  apply lt_top_iff_ne_top.mpr
  exact ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (by exact_mod_cast Nat.factorial_ne_zero n)) ENNReal.ofReal_ne_top

theorem gammaNatShape_eq_withDensity_unitExp (n : ℕ) :
    gammaMeasure (n + 1) 1 = (expMeasure 1).withDensity (gammaNatShapeWeight n) := by
  unfold expMeasure gammaMeasure
  have hPDF : Measurable (gammaPDF 1 1) := ENNReal.measurable_ofReal.comp (measurable_gammaPDFReal _ _)
  rw [← withDensity_mul _ hPDF (measurable_gammaNatShapeWeight n)]
  apply withDensity_congr_ae
  filter_upwards with x
  by_cases h : 0 ≤ x
  · have h₀ : gammaPDF 1 1 x = ENNReal.ofReal (Real.exp (-x)) := by
      simpa only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul]
        using (gammaPDF_natShape_one (k := 0) h)
    change gammaPDF (n + 1) 1 x = gammaPDF 1 1 x * gammaNatShapeWeight n x
    rw [h₀, gammaPDF_natShape_one h, gammaNatShapeWeight,
      ENNReal.ofReal_mul (pow_nonneg h _)]
    ac_rfl
  · have h₀ : x < 0 := lt_of_not_ge h
    change gammaPDF (n + 1) 1 x = gammaPDF 1 1 x * gammaNatShapeWeight n x
    rw [gammaPDF_of_neg h₀, gammaPDF_of_neg h₀, zero_mul]

theorem ae_gammaNatShape_pos (n : ℕ) : ∀ᵐ x ∂gammaMeasure (n + 1) 1, 0 < x := by
  rw [gammaNatShape_eq_withDensity_unitExp]
  exact (withDensity_absolutelyContinuous _ _).ae_le ae_unitExp_pos

theorem ae_gammaNatShapeWeight_toReal (n : ℕ) :
    ∀ᵐ x ∂expMeasure 1, (gammaNatShapeWeight n x).toReal = (n.factorial : ℝ)⁻¹ * x ^ n := by
  filter_upwards [ae_unitExp_nonneg] with x hx
  rw [gammaNatShapeWeight, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (pow_nonneg hx _)]

theorem integral_gammaNatShape_eq_unitExp (n : ℕ) (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaMeasure (n + 1) 1) = (n.factorial : ℝ)⁻¹ * ∫ x, x ^ n * f x ∂expMeasure 1 := by
  rw [gammaNatShape_eq_withDensity_unitExp, integral_withDensity_eq_integral_toReal_smul
    (measurable_gammaNatShapeWeight n) (ae_of_all _ (gammaNatShapeWeight_lt_top n)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_gammaNatShapeWeight_toReal n] with x hx
  rw [smul_eq_mul, hx, mul_assoc]

theorem integrable_gammaNatShape_of_unitExp (n : ℕ) {f : ℝ → ℝ}
    (h : Integrable (fun x ↦ x ^ n * f x) (expMeasure 1)) : Integrable f (gammaMeasure (n + 1) 1) := by
  rw [gammaNatShape_eq_withDensity_unitExp, integrable_withDensity_iff_integrable_smul'
    (measurable_gammaNatShapeWeight n) (ae_of_all _ (gammaNatShapeWeight_lt_top n))]
  refine (h.const_mul (n.factorial : ℝ)⁻¹).congr ?_
  filter_upwards [ae_gammaNatShapeWeight_toReal n] with x hx
  simp only [smul_eq_mul, hx, mul_assoc]

theorem integrable_gammaNatShape_pow_mul_log (n k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.log x) (gammaMeasure (n + 1) 1) := by
  apply integrable_gammaNatShape_of_unitExp
  simpa only [pow_add, mul_assoc] using integrable_unitExp_pow_mul_log (n + k)

theorem integral_gammaNatShape_pow_mul_log (n k : ℕ) :
    (∫ x : ℝ, x ^ k * Real.log x ∂gammaMeasure (n + 1) 1) =
      ((n + k).factorial : ℝ) / (n.factorial : ℝ) *
        ((harmonic (n + k) : ℝ) - Real.eulerMascheroniConstant) := by
  rw [integral_gammaNatShape_eq_unitExp]
  simp_rw [← mul_assoc, ← pow_add, integral_unitExp_pow_mul_log]
  ring

theorem integrable_gammaNatShape_pow_mul_log_sq (n k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.log x ^ 2) (gammaMeasure (n + 1) 1) := by
  apply integrable_gammaNatShape_of_unitExp
  simpa only [pow_add, mul_assoc] using integrable_unitExp_pow_mul_log_sq (n + k)

end NHBandPoisson
