module

public import PeriodicBands.PhysicalOriginalRow
public import PeriodicBands.GreedyProjectionMeasurable

/-! # A fresh original row after a measurably revealed orthogonal quotient

Only the actual projection operator is required to be Borel. Its quotient
basis is chosen pointwise inside each scalar section and is never assumed
to be a measurable function of the outside data.
-/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem physical_projection_trial_measurableSet {Ω : Type*} [MeasurableSpace Ω] {w : ℕ}
    (s : ℝ) (θ : Fin w → ℝ) (D : Fin w → ℂ)
    (R : Ω → EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (hR : Measurable R) (b : ℝ) :
    MeasurableSet {z : Ω × (Fin w → ℝ) | ‖R z.1 (physicalOriginalRow s θ D z.2)‖ < b} := by
  have hPair : Measurable (fun z : Ω × (Fin w → ℝ) => (R z.1, physicalOriginalRow s θ D z.2)) :=
    (hR.comp measurable_fst).prodMk ((physicalOriginalRow_continuous s θ D).measurable.comp measurable_snd)
  have hCont : Continuous (fun z : (EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) ×
      EuclideanSpace ℂ (Fin w) => z.1 z.2) := continuous_fst.clm_apply continuous_snd
  have hApp := hCont.measurable.comp hPair
  exact measurableSet_lt hApp.norm measurable_const

theorem OriginalOrthogonalRowBound.independent_outside_projection
    {F : Type*} {laws : F → RealEntryLaw} {ell L a : ℝ}
    (hSmall : OriginalOrthogonalRowBound laws ell L a)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {s : ℝ} (hs : 0 < s) (w : ℕ) (tags : Fin w → F) (θ : Fin w → ℝ)
    (hθ : ∀ j, θ j ∈ Set.Icc ell L) (D : Fin w → ℂ)
    (R : Ω → EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w))
    (hRMeas : Measurable R) (hR : ∀ᵐ ω ∂μ, IsStarProjection (R ω))
    (r : ℕ) (hRank : ∀ᵐ ω ∂μ, r ≤ Module.finrank ℂ (R ω).range) :
    (μ.prod (Measure.pi (fun j => (laws (tags j)).law))).real
      {z | ‖R z.1 (physicalOriginalRow s θ D z.2)‖ < a * Real.sqrt ((r : ℝ) / s)} ≤
      3 * Real.exp (-a * r) := by
  let ν := Measure.pi (fun j => (laws (tags j)).law)
  let E : Set (Ω × (Fin w → ℝ)) :=
    {z | ‖R z.1 (physicalOriginalRow s θ D z.2)‖ < a * Real.sqrt ((r : ℝ) / s)}
  have hE : MeasurableSet E := physical_projection_trial_measurableSet s θ D R hRMeas _
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint : ∀ᵐ ω ∂μ, ν.real {x | (ω, x) ∈ E} ≤ 3 * Real.exp (-a * r) := by
    filter_upwards [hR, hRank] with ω hω hωRank
    exact hSmall.physical hs w tags θ hθ D (R ω) hω r hωRank
  have h := integral_mono_ae (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa using h

end PeriodicBands
