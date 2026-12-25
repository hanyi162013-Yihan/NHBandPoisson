module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! # Uniform pointwise estimates integrated over a finite area measure -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem probability_times_area_failed_event {Ω Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsFiniteMeasure μ] (ν : Measure Z) [IsFiniteMeasure ν]
    {E : Set (Ω × Z)} (hE : MeasurableSet E) {p : ℝ} (hp : 0 ≤ p)
    (hPoint : ∀ z, μ.real ((fun x => (x, z)) ⁻¹' E) ≤ p) :
    (μ.prod ν).real E ≤ ν.real Set.univ * p := by
  have hPoint' (z : Z) : μ ((fun x => (x, z)) ⁻¹' E) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (hPoint z)
  have hProd : μ.prod ν E ≤ ENNReal.ofReal p * ν Set.univ := by
    rw [Measure.prod_apply_symm hE]
    exact (lintegral_mono (fun z => hPoint' z)).trans_eq (lintegral_const _)
  have hReal := ENNReal.toReal_mono (by finiteness) hProd
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp, measureReal_def, mul_comm] using hReal

theorem probability_times_area_integral_bound {Ω Z : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure Z) [IsFiniteMeasure ν]
    (f : Ω × Z → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hi : ∀ z, Integrable (fun x => f (x, z)) μ)
    {R : ℝ} (hR : 0 ≤ R) (hPoint : ∀ z, (∫ x, f (x, z) ∂μ) ≤ R) :
    Integrable f (μ.prod ν) ∧ (∫ x, f x ∂μ.prod ν) ≤ ν.real Set.univ * R := by
  have hInner (z : Z) : (∫⁻ x, ENNReal.ofReal (f (x, z)) ∂μ) ≤ ENNReal.ofReal R := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi z) (ae_of_all μ (fun x => hf0 (x, z)))]
    exact ENNReal.ofReal_le_ofReal (hPoint z)
  have hJoint : (∫⁻ x, ENNReal.ofReal (f x) ∂μ.prod ν) ≤ ENNReal.ofReal R * ν Set.univ := by
    rw [lintegral_prod_symm _ hf.ennreal_ofReal.aemeasurable]
    exact (lintegral_mono hInner).trans_eq (lintegral_const _)
  have hFinite : (∫⁻ x, ENNReal.ofReal (f x) ∂μ.prod ν) ≠ ⊤ :=
    ne_top_of_le_ne_top (by finiteness) hJoint
  have hInt := (lintegral_ofReal_ne_top_iff_integrable hf.aestronglyMeasurable (ae_of_all _ hf0)).mp hFinite
  refine ⟨hInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hInt (ae_of_all _ hf0)] at hJoint
  have hReal := ENNReal.toReal_mono (by finiteness) hJoint
  rw [ENNReal.toReal_ofReal (integral_nonneg hf0), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hR] at hReal
  simpa only [measureReal_def, mul_comm] using hReal

end PeriodicBands
