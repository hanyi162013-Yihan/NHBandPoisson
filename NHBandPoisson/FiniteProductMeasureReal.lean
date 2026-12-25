module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Prod

/-! Real masses of measurable sets under finite product measures
are integrals of the corresponding real section masses. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal

namespace NHBandPoisson

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem measureReal_prod_apply_sections (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] {D : Set (X × Y)} (hD : MeasurableSet D) :
    (μ.prod ν).real D = ∫ x, ν.real (Prod.mk x ⁻¹' D) ∂μ := by
  change ((μ.prod ν) D).toReal = _
  rw [Measure.prod_apply hD]
  exact (integral_toReal (measurable_measure_prodMk_left hD).aemeasurable
    (ae_of_all _ fun x ↦ measure_lt_top ν (Prod.mk x ⁻¹' D))).symm

theorem measureReal_prod_apply_sections_symm (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] {D : Set (X × Y)} (hD : MeasurableSet D) :
    (μ.prod ν).real D = ∫ y, μ.real ((fun x ↦ (x, y)) ⁻¹' D) ∂ν := by
  change ((μ.prod ν) D).toReal = _
  rw [Measure.prod_apply_symm hD]
  exact (integral_toReal (measurable_measure_prodMk_right hD).aemeasurable
    (ae_of_all _ fun y ↦ measure_lt_top μ ((fun x ↦ (x, y)) ⁻¹' D))).symm

theorem abs_measureReal_prod_sub_le_of_sections (μ μ' : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] (ν : Measure Y) [IsProbabilityMeasure ν]
    {D : Set (X × Y)} (hD : MeasurableSet D) {ε : ℝ}
    (hBound : ∀ y, |μ.real ((fun x ↦ (x, y)) ⁻¹' D) - μ'.real ((fun x ↦ (x, y)) ⁻¹' D)| ≤ ε) :
    |(μ.prod ν).real D - (μ'.prod ν).real D| ≤ ε := by
  have hI (σ : Measure X) [IsFiniteMeasure σ] :
      Integrable (fun y ↦ σ.real ((fun x ↦ (x, y)) ⁻¹' D)) ν := by
    apply Integrable.of_bound ((measurable_measure_prodMk_right hD :
      Measurable (fun y ↦ σ ((fun x ↦ (x, y)) ⁻¹' D))).ennreal_toReal).aestronglyMeasurable (σ.real univ)
    exact ae_of_all _ fun y ↦ by
      change ‖σ.real ((fun x ↦ (x, y)) ⁻¹' D)‖ ≤ σ.real univ
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact measureReal_mono (subset_univ _)
  rw [measureReal_prod_apply_sections_symm μ ν hD, measureReal_prod_apply_sections_symm μ' ν hD,
    ← integral_sub (hI μ) (hI μ'), ← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (integrable_const ε) (ae_of_all _ fun y ↦ by
    rw [Real.norm_eq_abs]
    exact hBound y)).trans_eq (by simp [measureReal_def])

end NHBandPoisson
