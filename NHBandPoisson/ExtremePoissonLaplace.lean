module

public import NHBandPoisson.ExtremePoissonConfiguration
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The logarithmic extreme-coordinate process has intensity
`exp (-x) dx` and the corresponding Poisson Laplace functional. -/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped Classical ENNReal CompactlySupported Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

def extremeCoordinateIntensity : Measure ℝ :=
  ((volume : Measure ℂ).restrict (({0} : Set ℂ)ᶜ)).map logRadialExtremeCoordinate

theorem extremeCoordinateIntensity_Ioi (a : ℝ) :
    extremeCoordinateIntensity (Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
  let D := radialArea ⁻¹' Iio (Real.exp (-a))
  have hPre : (logRadialExtremeCoordinate ⁻¹' Ioi a) ∩ ({0} : Set ℂ)ᶜ = D \ {0} := by
    ext z
    by_cases hz : z = 0
    · simp [hz]
    · change (a < -Real.log (radialArea z) ∧ z ∉ ({0} : Set ℂ)) ↔
        (radialArea z < Real.exp (-a) ∧ z ∉ ({0} : Set ℂ))
      rw [show a < -Real.log (radialArea z) ↔ Real.log (radialArea z) < -a by constructor <;> intro h <;> linarith,
        Real.log_lt_iff_lt_exp (radialArea_pos_of_ne_zero hz)]
  rw [extremeCoordinateIntensity, Measure.map_apply measurable_logRadialExtremeCoordinate measurableSet_Ioi,
    Measure.restrict_apply (measurable_logRadialExtremeCoordinate measurableSet_Ioi), hPre, measure_sdiff_null (by simp)]
  change (volume : Measure ℂ) (radialArea ⁻¹' Iio (Real.exp (-a))) = _
  rw [← Measure.map_apply continuous_radialArea.measurable measurableSet_Iio, volume_map_radialArea,
    Measure.restrict_apply measurableSet_Iio, inter_comm, Ici_inter_Iio, Real.volume_Ico, sub_zero]

theorem extremeCoordinateIntensity_eq_density :
    extremeCoordinateIntensity = (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x))) := by
  let ν := (volume : Measure ℝ).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x)))
  have hν (a : ℝ) : ν (Ioi a) = ENNReal.ofReal (Real.exp (-a)) := by
    rw [withDensity_apply _ measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi a)
        (ae_of_all _ fun x ↦ (Real.exp_pos (-x)).le),
      integral_exp_neg_Ioi]
  apply Measure.ext_of_Ioc' extremeCoordinateIntensity ν
  · intro a b _
    apply measure_ne_top_of_subset Ioc_subset_Ioi_self
    rw [extremeCoordinateIntensity_Ioi]
    exact ENNReal.ofReal_ne_top
  · intro a b hab
    have hSet : Ioi a \ Ioi b = Ioc a b := by ext x; simp [and_comm]
    have hSub : Ioi b ⊆ Ioi a := fun _ hx ↦ hab.trans hx
    rw [← hSet, measure_sdiff (μ := extremeCoordinateIntensity) hSub
        measurableSet_Ioi.nullMeasurableSet (by rw [extremeCoordinateIntensity_Ioi]; finiteness),
      measure_sdiff (μ := ν) hSub measurableSet_Ioi.nullMeasurableSet
        (by rw [hν]; finiteness),
      extremeCoordinateIntensity_Ioi, extremeCoordinateIntensity_Ioi, hν, hν]

def extremeCoordinateLaplace (f : ℝ → ℝ) : ℝ :=
  Real.exp (-(∫ x, (1 - Real.exp (-f x)) * Real.exp (-x)))

theorem integral_extremeCoordinatePoissonLaw_laplace (f : CompactLaplaceTest ℝ) :
    (∫ q, (laplace q f : ℝ) ∂(extremeCoordinatePoissonLaw : Measure ExtremeCoordinateProcess)) =
      extremeCoordinateLaplace f.val := by
  let g : PlanarLaplaceTest := ⟨pullbackExtremeCoordinateTest f.val, fun z ↦ by
    by_cases hz : z = 0
    · simp [pullbackExtremeCoordinateTest_apply, hz]
    · rw [pullbackExtremeCoordinateTest_apply, ite_eq_right hz]
      exact f.property _⟩
  have hF : Continuous (fun q : ExtremeCoordinateProcess ↦ (laplace q f : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply f).comp continuous_laplace)
  change (∫ q, (laplace q f : ℝ) ∂(unitPlanarPoissonLaw : Measure PlanarVagueMeasure).map
    extremeCoordinateConfiguration) = _
  rw [integral_map continuous_extremeCoordinateConfiguration.measurable.aemeasurable hF.aestronglyMeasurable]
  have hPoint (p : PlanarVagueMeasure) :
      (laplace (extremeCoordinateConfiguration p) f : ℝ) = (PlanarVagueMeasure.laplace p g : ℝ) := by
    change Real.exp (-testIntegral f.val (extremeCoordinateConfiguration p)) =
      Real.exp (-PlanarVagueMeasure.testIntegral g.val p)
    rw [testIntegral_extremeCoordinateConfiguration]
  simp_rw [hPoint]
  rw [integral_unitPlanarPoissonLaw_laplace]
  change Real.exp (-(∫ z : ℂ, 1 - Real.exp (-g.val z))) = extremeCoordinateLaplace f.val
  unfold extremeCoordinateLaplace
  congr 2
  let H (x : ℝ) := 1 - Real.exp (-f.val x)
  have hH : Measurable H := (continuous_const.sub f.val.continuous.neg.rexp).measurable
  have hInt : (∫ z : ℂ, 1 - Real.exp (-g.val z)) = ∫ x, H x ∂extremeCoordinateIntensity := by
    rw [extremeCoordinateIntensity, integral_map measurable_logRadialExtremeCoordinate.aemeasurable
      hH.aestronglyMeasurable, ← integral_indicator (measurableSet_singleton (0 : ℂ)).compl]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by by_cases hz : z = 0 <;> simp [g, H, hz, pullbackExtremeCoordinateTest_apply]
  rw [hInt, extremeCoordinateIntensity_eq_density]
  have hDensity : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x))) :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp continuous_neg).measurable)
  rw [integral_withDensity_eq_integral_toReal_smul hDensity
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) H]
  congr 1
  funext x
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, H, mul_comm]

end NHBandPoisson
