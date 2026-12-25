module

public import NHBandPoisson.CrossoverTubeProbability
public import Mathlib.MeasureTheory.Integral.Prod

/-! A nonnegative fibre estimate can be integrated over the random
frozen data after restricting to the transfer tube. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_frozenTube_abs_le {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (θ : Measure A) (μ : Measure Z) [SFinite μ] {T : ℝ}
    (H : A → ℝ) (F : A × Z → ℝ) (g : A → ℝ)
    (hH : Measurable H) (hF : Measurable F) (hG : ∀ x, 0 ≤ g x)
    (hI : ∀ x, H x ≤ T → Integrable (fun z ↦ F (x, z)) μ)
    (hBound : ∀ x, H x ≤ T → (∫ z, |F (x, z)| ∂μ) ≤ g x)
    (hg : Integrable g θ) :
    (∫⁻ p, if H p.1 ≤ T then ENNReal.ofReal |F p| else 0 ∂θ.prod μ) ≤
      ENNReal.ofReal (∫ x, g x ∂θ) := by
  let Q (p : A × Z) := if H p.1 ≤ T then ENNReal.ofReal |F p| else 0
  have hQ : Measurable Q := Measurable.ite (measurableSet_le (hH.comp measurable_fst) measurable_const)
    (continuous_abs.measurable.comp hF).ennreal_ofReal measurable_const
  change (∫⁻ p, Q p ∂θ.prod μ) ≤ _
  rw [lintegral_prod Q hQ.aemeasurable, ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ hG)]
  apply lintegral_mono
  intro x
  by_cases hx : H x ≤ T
  · simp only [Q, hx, ite_true]
    rw [← ofReal_integral_eq_lintegral_ofReal (hI x hx).abs (ae_of_all _ fun _ ↦ abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hBound x hx)
  · simp [Q, hx]

end NHBandPoisson
