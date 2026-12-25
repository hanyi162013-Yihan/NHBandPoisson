module

public import Mathlib.MeasureTheory.Integral.Prod

/-! # Actual conditional square bounds give joint integrability and a joint second-moment budget -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

theorem uniform_section_square_moment {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f : Ω × Ξ → ℝ) (hf : Measurable f) {K : ℝ}
    (hSection : ∀ x, Integrable (fun y => f (x, y) ^ 2) ν)
    (hBudget : ∀ x, (∫ y, f (x, y) ^ 2 ∂ν) ≤ K) :
    Integrable f (μ.prod ν) ∧ Integrable (fun p => f p ^ 2) (μ.prod ν) ∧
      (∫ p, f p ^ 2 ∂μ.prod ν) ≤ K := by
  have hSquareMeas : StronglyMeasurable (fun p => f p ^ 2) := (hf.pow_const 2).stronglyMeasurable
  have hOuter : Integrable (fun x => ∫ y, ‖f (x, y) ^ 2‖ ∂ν) μ := by
    apply (integrable_const K).mono' hSquareMeas.norm.integral_prod_right'.aestronglyMeasurable
    apply ae_of_all
    intro x
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f (x, _)))]
    rw [abs_of_nonneg (integral_nonneg (fun y => sq_nonneg (f (x, y))))]
    exact hBudget x
  have hSquare : Integrable (fun p => f p ^ 2) (μ.prod ν) :=
    (integrable_prod_iff hSquareMeas.aestronglyMeasurable).mpr ⟨ae_of_all _ hSection, hOuter⟩
  have hInt : Integrable f (μ.prod ν) := by
    apply ((integrable_const (1 : ℝ)).add hSquare).mono' hf.aestronglyMeasurable
    apply ae_of_all
    intro p
    change ‖f p‖ ≤ 1 + f p ^ 2
    rw [Real.norm_eq_abs]
    have hAbs := sq_abs (f p)
    nlinarith [sq_nonneg (|f p| - 1)]
  refine ⟨hInt, hSquare, ?_⟩
  rw [integral_prod _ hSquare]
  have h := integral_mono hSquare.integral_prod_left (integrable_const K) hBudget
  simpa only [integral_const, probReal_univ, one_smul] using h

end PeriodicBands
