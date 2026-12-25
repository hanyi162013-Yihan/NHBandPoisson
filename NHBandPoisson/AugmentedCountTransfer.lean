module

public import NHBandPoisson.AugmentedTracePairing

/-! After comparing the augmented counts, the collar counts bound the
remaining change in the original expected counts. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace NHBandPoisson

theorem lintegral_abs_count_sub_le_augmented {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A B C D : Ω → ℝ)
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) (hD : Measurable D)
    (hC₀ : ∀ x, 0≤C x) (hD₀ : ∀ x, 0≤D x) (E : ℝ≥0∞)
    (h : (∫⁻ x, ENNReal.ofReal |A x+D x-(B x+C x)| ∂μ)≤E) :
    (∫⁻ x, ENNReal.ofReal |A x-B x| ∂μ)≤E+(∫⁻ x, ENNReal.ofReal (C x) ∂μ)
      +(∫⁻ x, ENNReal.ofReal (D x) ∂μ) := by
  let F (x : Ω) := ENNReal.ofReal |A x+D x-(B x+C x)|
  let U (x : Ω) := ENNReal.ofReal (C x)
  let V (x : Ω) := ENNReal.ofReal (D x)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
    ((hA.add hD).sub (hB.add hC)))
  have hU : Measurable U := ENNReal.measurable_ofReal.comp hC
  have hFU : Measurable (fun x ↦ F x+U x) := hF.add hU
  calc
    _ ≤ ∫⁻ x, F x+U x+V x ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal |A x-B x|≤ F x+U x+V x
      unfold F U V
      rw [← ENNReal.ofReal_add (abs_nonneg _) (hC₀ x),
        ← ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (hC₀ x)) (hD₀ x)]
      exact ENNReal.ofReal_le_ofReal (abs_count_sub_le_augmented _ _ _ _ (hC₀ x) (hD₀ x))
    _ = (∫⁻ x, F x ∂μ)+(∫⁻ x, U x ∂μ)+(∫⁻ x, V x ∂μ) := by
      rw [lintegral_add_left hFU,lintegral_add_left hF]
    _ ≤ _ := add_le_add (add_le_add h le_rfl) le_rfl

end NHBandPoisson
