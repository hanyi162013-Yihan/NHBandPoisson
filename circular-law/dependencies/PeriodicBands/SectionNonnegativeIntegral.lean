module

public import Mathlib.MeasureTheory.Integral.Prod

/-! # A measurable nonnegative kernel with its actual integrable conditional mean is jointly integrable -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem nonnegative_section_integral_identity {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω × Ξ → ℝ) (hf : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (g : Ω → ℝ) (hgi : Integrable g μ)
    (hSection : ∀ x, Integrable (fun y => f (x, y)) ν)
    (hMean : ∀ x, (∫ y, f (x, y) ∂ν) = g x) :
    Integrable f (μ.prod ν) ∧ (∫ p, f p ∂μ.prod ν) = ∫ x, g x ∂μ := by
  have hOuter : Integrable (fun x => ∫ y, ‖f (x, y)‖ ∂ν) μ := by
    have hFun : (fun x => ∫ y, ‖f (x, y)‖ ∂ν) = g := by
      funext x
      simp_rw [Real.norm_eq_abs, abs_of_nonneg (hf0 (x, _))]
      exact hMean x
    rw [hFun]
    exact hgi
  have hInt : Integrable f (μ.prod ν) :=
    (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨ae_of_all _ hSection, hOuter⟩
  refine ⟨hInt, ?_⟩
  rw [integral_prod _ hInt]
  simp_rw [hMean]

end PeriodicBands
