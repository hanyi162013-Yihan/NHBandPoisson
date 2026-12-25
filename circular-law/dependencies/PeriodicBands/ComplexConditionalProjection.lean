module

public import PeriodicBands.ComplexPhysicalRow
public import PeriodicBands.GreedyProjectionMeasurable
public import PeriodicBands.ProductEventSections

/-! # A fresh complex row after an arbitrary independent, measurably revealed quotient -/

@[expose] public section
noncomputable section
open MeasureTheory EllipticLaw.Section4 ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem complex_physical_projection_trial_measurableSet {Ω : Type*} [MeasurableSpace Ω] {w : ℕ}
    (s : ℝ) (θ D : Fin w → ℂ)
    (R : Ω → EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (hR : Measurable R) (b : ℝ) :
    MeasurableSet {z : Ω × (Fin w → ℂ) | ‖R z.1 (complexPhysicalRow s θ D z.2)‖ < b} := by
  have hPair : Measurable (fun z : Ω × (Fin w → ℂ) => (R z.1, complexPhysicalRow s θ D z.2)) :=
    (hR.comp measurable_fst).prodMk ((complex_physical_row_continuous s θ D).measurable.comp measurable_snd)
  have hCont : Continuous (fun z : (EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) ×
      EuclideanSpace ℂ (Fin w) => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  exact measurableSet_lt (hCont.measurable.comp hPair).norm measurable_const

theorem ComplexWeightedOrthogonalRowBound.independent_outside_projection
    {F : Type*} {laws : F → CenteredUnitLaw} {ell L a : ℝ}
    (hSmall : ComplexWeightedOrthogonalRowBound laws ell L a)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) (w : ℕ) (tags : Fin w → F) (θ : Fin w → ℂ)
    (hθ : ∀ j, ‖θ j‖ ∈ Set.Icc ell L) (D : Fin w → ℂ)
    (R : Ω → EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w))
    (hRMeas : Measurable R) (hR : ∀ᵐ ω ∂μ, IsStarProjection (R ω))
    (r : ℕ) (hRank : ∀ᵐ ω ∂μ, r ≤ Module.finrank ℂ (R ω).range) :
    (μ.prod (Measure.pi (fun j => (laws (tags j)).law))).real
      {z | ‖R z.1 (complexPhysicalRow s θ D z.2)‖ < a * Real.sqrt ((r : ℝ) / s)} ≤
      3 * Real.exp (-a * r) := by
  let ν := Measure.pi (fun j => (laws (tags j)).law)
  let E : Set (Ω × (Fin w → ℂ)) :=
    {z | ‖R z.1 (complexPhysicalRow s θ D z.2)‖ < a * Real.sqrt ((r : ℝ) / s)}
  have hE : MeasurableSet E := complex_physical_projection_trial_measurableSet s θ D R hRMeas _
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint : ∀ᵐ ω ∂μ, ν.real {x | (ω, x) ∈ E} ≤ 3 * Real.exp (-a * r) := by
    filter_upwards [hR, hRank] with ω hω hωRank
    exact hSmall.physical hs w tags θ hθ D (R ω) hω r hωRank
  have h := integral_mono_ae (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa using h

end PeriodicBands
