module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! Under the squared Jacobian weight, the normalized Palm
determinant is bounded by the mixed pin and test moment. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

theorem ae_pinDet_ne_zero_withDensity (μ : Measure Ω) {d : Ω → ℂ} (hd : Measurable d) :
    ∀ᵐ x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (‖d x‖^2)), d x≠0 := by
  apply (ae_withDensity_iff (hd.norm.pow_const (2:ℕ)).ennreal_ofReal).mpr
  exact ae_of_all _ fun x hx hz ↦ hx (by simp [hz])

/-- Multiplication by the pin Jacobian cancels the denominator wherever
it is nonzero. The inequality also covers the zero set of that Jacobian. -/
theorem lintegral_crossoverPalmDetRatio_le (μ : Measure Ω) {d p : Ω → ℂ}
    (hd : Measurable d) (hp : Measurable p) (t : ℂ) :
    (∫⁻ x, ENNReal.ofReal (‖t*p x/d x‖^2) ∂μ.withDensity (fun x ↦ ENNReal.ofReal (‖d x‖^2))) ≤
      ENNReal.ofReal (‖t‖^2)*(∫⁻ x,ENNReal.ofReal (‖p x‖^2) ∂μ) := by
  have hf : Measurable (fun x ↦ ENNReal.ofReal (‖d x‖^2)) := (hd.norm.pow_const (2:ℕ)).ennreal_ofReal
  have hg : Measurable (fun x ↦ ENNReal.ofReal (‖t*p x/d x‖^2)) :=
    (((measurable_const.mul hp).div hd).norm.pow_const (2:ℕ)).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul μ hf hg,
    ← lintegral_const_mul _ ((hp.norm.pow_const (2:ℕ)).ennreal_ofReal)]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (‖d x‖^2)*ENNReal.ofReal (‖t*p x/d x‖^2)≤
    ENNReal.ofReal (‖t‖^2)*ENNReal.ofReal (‖p x‖^2)
  by_cases hx : d x=0
  · simp [hx]
  · rw [← ENNReal.ofReal_mul (sq_nonneg ‖d x‖),← ENNReal.ofReal_mul (sq_nonneg ‖t‖),
      norm_div,norm_mul,div_pow,mul_pow]
    exact le_of_eq (congrArg ENNReal.ofReal (mul_div_cancel₀ _
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))))

end NHBandPoisson
