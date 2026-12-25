module

public import PeriodicBands.ProductEventSections

/-! # A uniform section bound plus a single outside exceptional probability -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands

theorem product_event_real_le_bad_plus_bound {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (Ω × Ξ)} (hE : MeasurableSet E) {Bad : Set Ω} (hBad : MeasurableSet Bad)
    {p : ℝ} (hp : 0 ≤ p) (hBound : ∀ ω, ω ∉ Bad → ν.real {x | (ω, x) ∈ E} ≤ p) :
    (μ.prod ν).real E ≤ μ.real Bad + p := by
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hIndicator : Integrable (Bad.indicator (fun _ : Ω => (1 : ℝ))) μ :=
    (integrable_const _).indicator hBad
  have hPoint (ω : Ω) : ν.real {x | (ω, x) ∈ E} ≤ Bad.indicator (fun _ : Ω => (1 : ℝ)) ω + p := by
    by_cases hω : ω ∈ Bad
    · rw [Set.indicator_of_mem hω]
      have hOne : ν.real {x | (ω, x) ∈ E} ≤ 1 := measureReal_le_one
      linarith
    · rw [Set.indicator_of_notMem hω, zero_add]
      exact hBound ω hω
  calc
    _ ≤ ∫ ω, Bad.indicator (fun _ : Ω => (1 : ℝ)) ω + p ∂μ :=
      integral_mono (section_probability_integrable μ ν hE) (hIndicator.add (integrable_const _)) hPoint
    _ = _ := by
      rw [integral_add hIndicator (integrable_const _), integral_indicator_const (1 : ℝ) hBad]
      simp

end PeriodicBands
