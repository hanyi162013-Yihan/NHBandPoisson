module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Analysis.Normed.Module.Basic

/-! Integrate a linewise mass-splitting estimate without choosing a transverse chart. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

/-- Translation invariance and Tonelli turn linewise density and test-function
bounds into a bound on the full weighted integral. -/
theorem lintegral_mul_le_of_directional_averaging {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (μ : Measure E) [SFinite μ] [Measure.IsAddRightInvariant μ]
    (h : E) {ρ f g : E → ℝ≥0∞} (hρ : Measurable ρ) (hf : Measurable f)
    (C : ℝ≥0∞)
    (hdom : ∀ x, ρ x ≤ C * ∫⁻ t : ℝ, ρ (x + t • h))
    (hsplit : ∀ x, (∫⁻ t : ℝ, f (x - t • h)) ≤ g x) :
    (∫⁻ x, f x * ρ x ∂μ) ≤ C * ∫⁻ x, ρ x * g x ∂μ := by
  let A (p : E × ℝ) : E := p.1 + p.2 • h
  let B (p : ℝ × E) : E := p.2 - p.1 • h
  have hA : Measurable A := by
    exact (show Continuous A by unfold A; fun_prop).measurable
  have hB : Measurable B := by
    exact (show Continuous B by unfold B; fun_prop).measurable
  let F (p : E × ℝ) := f p.1 * ρ (A p)
  let G (p : ℝ × E) := ρ p.2 * f (B p)
  have hF : Measurable F := (hf.comp measurable_fst).mul (hρ.comp hA)
  have hG : Measurable G := (hρ.comp measurable_snd).mul (hf.comp hB)
  have hl (t : ℝ) : (∫⁻ x, F (x, t) ∂μ) = ∫⁻ x, G (t, x) ∂μ := by
    have ht := (measurePreserving_add_right μ (t • h)).lintegral_comp
      (hG.comp (measurable_const.prodMk measurable_id) : Measurable (fun x ↦ G (t, x)))
    simpa only [Function.comp_apply, G, B, add_sub_cancel_right, F, A, mul_comm] using ht
  have hm : Measurable (fun x ↦ ∫⁻ t : ℝ, F (x, t)) := Measurable.lintegral_prod_right hF
  have hForward (x : E) : Measurable (fun t : ℝ ↦ ρ (x + t • h)) :=
    hρ.comp (show Continuous (fun t : ℝ ↦ x + t • h) by fun_prop).measurable
  have hBackward (x : E) : Measurable (fun t : ℝ ↦ f (x - t • h)) :=
    hf.comp (show Continuous (fun t : ℝ ↦ x - t • h) by fun_prop).measurable
  calc
    _ ≤ ∫⁻ x, C * (∫⁻ t : ℝ, F (x, t)) ∂μ := by
      apply lintegral_mono
      intro x
      change f x * ρ x ≤ C * (∫⁻ t : ℝ, F (x, t))
      rw [show (∫⁻ t : ℝ, F (x, t)) = f x * (∫⁻ t : ℝ, ρ (x + t • h)) by
        change (∫⁻ t : ℝ, f x * ρ (x + t • h)) = _
        exact lintegral_const_mul (f x) (hForward x)]
      rw [← mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hdom x) zero_le
    _ = C * ∫⁻ t : ℝ, ∫⁻ x, F (x, t) ∂μ := by
      rw [lintegral_const_mul _ hm, lintegral_lintegral_swap hF.aemeasurable]
    _ = C * ∫⁻ t : ℝ, ∫⁻ x, G (t, x) ∂μ := by simp only [hl]
    _ = C * ∫⁻ x, (∫⁻ t : ℝ, G (t, x)) ∂μ := by rw [lintegral_lintegral_swap hG.aemeasurable]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply lintegral_mono
      intro x
      change (∫⁻ t : ℝ, ρ x * f (x - t • h)) ≤ _
      rw [lintegral_const_mul _ (hBackward x)]
      exact mul_le_mul_of_nonneg_left (hsplit x) zero_le

end NHBandPoisson
