module

public import PeriodicBands.ProductEventSections

/-! # A probability-times-bound estimate for an exceptional event -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicBands

theorem integral_le_constant_add_bad_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (q : Ω → ℝ) (hq : Integrable q μ)
    (B : Set Ω) (hB : MeasurableSet B) {C : ℝ} (hC : 0 ≤ C)
    (hq1 : ∀ᵐ x ∂μ, q x ≤ 1) (hqGood : ∀ᵐ x ∂μ, x ∉ B → q x ≤ C) :
    (∫ x, q x ∂μ) ≤ C + μ.real B := by
  have hDom : Integrable (fun x => C + B.indicator (fun _ => (1 : ℝ)) x) μ :=
    (integrable_const _).add ((integrable_const _).indicator hB)
  have hPoint : ∀ᵐ x ∂μ, q x ≤ C + B.indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [hq1, hqGood] with x hx hy
    by_cases hb : x ∈ B
    · rw [Set.indicator_of_mem hb]
      linarith
    · rw [Set.indicator_of_notMem hb, add_zero]
      exact hy hb
  have h := integral_mono_ae hq hDom hPoint
  simpa only [integral_add (integrable_const _) ((integrable_const _).indicator hB),
    integral_const, probReal_univ, one_smul, integral_indicator_const (1 : ℝ) hB,
    smul_eq_mul, mul_one, one_mul] using h

end PeriodicBands
