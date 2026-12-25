module

public import PeriodicBands.ResamplingSquareIteration

/-! # Integrating an actual nonnegative function from its conditional first-moment bound -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem conditional_nonnegative_moment {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω × Ξ → ℝ} (hFm : Measurable F) (hF : ∀ p, 0 ≤ F p)
    {A : Ω → ℝ} (hAi : Integrable A μ) {c : ℝ}
    (hSec : ∀ᵐ x ∂μ, Integrable (fun y => F (x, y)) ν)
    (hMean : ∀ᵐ x ∂μ, (∫ y, F (x, y) ∂ν) ≤ c * A x) :
    Integrable F (μ.prod ν) ∧ (∫ p, F p ∂μ.prod ν) ≤ c * (∫ x, A x ∂μ) := by
  have hNorm (x : Ω) : (∫ y, ‖F (x, y)‖ ∂ν) = ∫ y, F (x, y) ∂ν := by
    apply integral_congr_ae
    exact ae_of_all ν (fun y => Real.norm_of_nonneg (hF (x, y)))
  have hInnerInt : Integrable (fun x => ∫ y, ‖F (x, y)‖ ∂ν) μ := by
    apply (hAi.const_mul c).mono_nonneg
      (hFm.norm.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
      (ae_of_all μ (fun x => integral_nonneg (fun y => norm_nonneg _)))
    simpa only [hNorm] using hMean
  have hFi := (integrable_prod_iff hFm.aestronglyMeasurable).mpr ⟨hSec, hInnerInt⟩
  refine ⟨hFi, ?_⟩
  rw [integral_prod F hFi, ← integral_const_mul]
  exact integral_mono_ae hFi.integral_prod_left (hAi.const_mul c) hMean

end PeriodicBands
