module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Product event probabilities as integrals of section probabilities -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace PeriodicBands

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
variable (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem section_probability_measurable {E : Set (Ω × Ξ)} (hE : MeasurableSet E) :
    Measurable (fun x => ν.real {y | (x, y) ∈ E}) :=
  (measurable_measure_prodMk_left hE).ennreal_toReal

theorem section_probability_integrable {E : Set (Ω × Ξ)} (hE : MeasurableSet E) :
    Integrable (fun x => ν.real {y | (x, y) ∈ E}) μ := by
  apply (integrable_const (1 : ℝ)).mono' (section_probability_measurable ν hE).aestronglyMeasurable
  exact ae_of_all _ (fun x => by rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)

theorem product_event_real_eq_integral_sections {E : Set (Ω × Ξ)} (hE : MeasurableSet E) :
    (μ.prod ν).real E = ∫ x, ν.real {y | (x, y) ∈ E} ∂μ := by
  have hInt : Integrable (E.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
    (integrable_const _).indicator hE
  calc
    _ = ∫ z, E.indicator (fun _ => (1 : ℝ)) z ∂μ.prod ν := by
      rw [integral_indicator_const (1 : ℝ) hE]
      simp
    _ = ∫ x, ∫ y, E.indicator (fun _ => (1 : ℝ)) (x, y) ∂ν ∂μ := integral_prod _ hInt
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      change (∫ y, E.indicator (fun _ => (1 : ℝ)) (x, y) ∂ν) = ν.real {y | (x, y) ∈ E}
      have hEq : (fun y => E.indicator (fun _ => (1 : ℝ)) (x, y)) =
          (Prod.mk x ⁻¹' E).indicator (fun _ => (1 : ℝ)) := rfl
      rw [hEq, integral_indicator_const (1 : ℝ) (measurable_prodMk_left hE)]
      simp only [smul_eq_mul, mul_one]
      rfl

end PeriodicBands
