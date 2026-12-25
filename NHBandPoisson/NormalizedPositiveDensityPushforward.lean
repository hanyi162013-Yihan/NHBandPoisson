module

public import NHBandPoisson.NormalizedPositiveDensityLimit
public import NHBandPoisson.GaussianPrecisionDensity

/-! Positive normalization cancels both a reference-measure scaling and
a constant multiplier of the density. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem map_normalizedPositiveDensityLaw_of_scaled_measure {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [NeZero μ] [NeZero ν]
    (e : X → Y) (he : Measurable e) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hMap : μ.map e = ENNReal.ofReal b • ν)
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hFI : Integrable f μ) (hGI : Integrable g ν)
    (hFP : ∀ x, 0 < f x) (hGP : ∀ y, 0 < g y)
    (hEq : ∀ x, f x = a * g (e x)) :
    (normalizedPositiveDensityLaw μ f hf hFI hFP).map e =
      normalizedPositiveDensityLaw ν g hg hGI hGP := by
  let z := ∫ x, f x ∂μ
  let w := ∫ y, g y ∂ν
  have hw : 0 < w := integral_pos_of_measurable_pos ν hg hGI hGP
  have hZW : z = a * (b * w) := by
    have h := integral_map he.aemeasurable (μ := μ) hg.aestronglyMeasurable
    calc
      _ = ∫ x, a * g (e x) ∂μ := integral_congr_ae (ae_of_all _ hEq)
      _ = a * (b * w) := by
        rw [integral_const_mul, ← h, hMap, integral_smul_measure, ENNReal.toReal_ofReal hb.le]
        rfl
  let D (y : Y) := ENNReal.ofReal (g y / w)
  have hD : Measurable D := (hg.div_const _).ennreal_ofReal
  have hDens (x : X) : ENNReal.ofReal (f x / z) = ENNReal.ofReal b⁻¹ * D (e x) := by
    unfold D
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le), hEq, hZW]
    congr 1
    field_simp [ha.ne', hb.ne', hw.ne']
  have hPres : MeasurePreserving e μ (ENNReal.ofReal b • ν) := ⟨he, hMap⟩
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.withDensity (fun x ↦ ENNReal.ofReal (f x / z))).map e = ν.withDensity D
  simp_rw [hDens]
  change (μ.withDensity (ENNReal.ofReal b⁻¹ • (D ∘ e))).map e = _
  rw [withDensity_smul _ (hD.comp he), Measure.map_smul _ he.aemeasurable,
    map_withDensity_comp_of_measurePreserving hPres hD, withDensity_smul_measure, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne', ENNReal.ofReal_one, one_smul]

end NHBandPoisson
