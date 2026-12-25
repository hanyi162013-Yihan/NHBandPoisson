module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Signed exponential moments control the moments of the absolute value. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_exp_abs_le_signed_sum {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (t*|f x|)) ∂μ) ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (t*f x)) ∂μ)+
        ∫⁻ x, ENNReal.ofReal (Real.exp ((-t)*f x)) ∂μ := by
  let F (x : X) := ENNReal.ofReal (Real.exp (t*f x))
  let G (x : X) := ENNReal.ofReal (Real.exp ((-t)*f x))
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (hf.const_mul t).exp
  change _ ≤ (∫⁻ x,F x ∂μ)+(∫⁻ x,G x ∂μ)
  rw [← lintegral_add_left hF]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (Real.exp (t*|f x|)) ≤ F x+G x
  rcases le_total 0 (f x) with h | h
  · rw [abs_of_nonneg h]
    exact le_self_add
  · rw [abs_of_nonpos h,show t*(-f x) = (-t)*f x by rw [mul_neg,neg_mul]]
    exact le_add_self

theorem lintegral_pow_le_factorial_mul_lintegral_exp {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {f : X → ℝ} (hf : Measurable f) (h₀ : ∀ x, 0 ≤ f x) (m : ℕ) :
    (∫⁻ x, ENNReal.ofReal ((f x)^m) ∂μ) ≤ (m.factorial:ℝ≥0∞)*
      ∫⁻ x, ENNReal.ofReal (Real.exp (f x)) ∂μ := by
  have hF : Measurable (fun x ↦ ENNReal.ofReal (Real.exp (f x))) :=
    ENNReal.measurable_ofReal.comp hf.exp
  rw [← lintegral_const_mul _ hF]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal ((f x)^m) ≤ (m.factorial:ℝ≥0∞)*ENNReal.ofReal (Real.exp (f x))
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal
    (((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))).mp
      (Real.pow_div_factorial_le_exp (f x) (h₀ x) m)).trans_eq (mul_comm _ _))

end NHBandPoisson
