module

public import PeriodicBands.ProbabilityAreaBudgets

/-! # Almost-everywhere fiber bounds suffice for an area exceptional event -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem probability_times_area_failed_event_ae {Ω Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Z) [IsFiniteMeasure ν]
    {E : Set (Ω × Z)} (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (hPoint : ∀ᵐ z ∂ν, μ.real ((fun x => (x, z)) ⁻¹' E) ≤ p) :
    (μ.prod ν).real E ≤ ν.real Set.univ * p := by
  have hPoint' : ∀ᵐ z ∂ν, μ ((fun x => (x, z)) ⁻¹' E) ≤ ENNReal.ofReal p := by
    filter_upwards [hPoint] with z hz
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal hz
  have hProd : μ.prod ν E ≤ ENNReal.ofReal p * ν Set.univ := by
    rw [Measure.prod_apply_symm hE]
    exact (lintegral_mono_ae hPoint').trans_eq (lintegral_const _)
  have hReal := ENNReal.toReal_mono (by finiteness) hProd
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp, measureReal_def, mul_comm] using hReal

end PeriodicBands
