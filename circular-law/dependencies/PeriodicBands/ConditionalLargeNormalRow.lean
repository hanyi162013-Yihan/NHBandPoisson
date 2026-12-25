module

public import PeriodicBands.LargeCoordinateNormal
public import PeriodicBands.ConditionalOrthogonalRow

/-! # Conditional scalar tests without selecting a measurable unit normal

On each good outside section, existence of one large-coordinate normal is
enough. The measured event only involves the explicit Borel projection.
-/

@[expose] public section
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem WeightedComplexPatternConcentration.good_projection_scalar_probability
    {F : Type*} {laws : F → RealEntryLaw} {ell c C : ℝ}
    (hSmall : WeightedComplexPatternConcentration laws ell c C) (hC : 0 ≤ C)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {w k : ℕ} (hk : 0 < k) {s β : ℝ} (hs : 0 < s) (hβ : 0 < β)
    (tags : Fin w → F) (θ : Fin w → ℝ) (hθ : ∀ j, ell ≤ θ j) (D : Fin w → ℂ)
    (R : Ω → EuclideanSpace ℂ (Fin w) →L[ℂ] EuclideanSpace ℂ (Fin w)) (hRMeas : Measurable R)
    (Good : Set Ω) (hGood : MeasurableSet Good)
    (hGeometry : ∀ ω ∈ Good, IsStarProjection (R ω) ∧ LargeCoordinateNormal (R ω) β k) :
    (μ.prod (Measure.pi (fun j => (laws (tags j)).law))).real
      {z | z.1 ∈ Good ∧ ‖R z.1 (physicalOriginalRow s θ D z.2)‖ < c * β / Real.sqrt s} ≤
        C / Real.sqrt k := by
  let ν := Measure.pi (fun j => (laws (tags j)).law)
  let E : Set (Ω × (Fin w → ℝ)) :=
    {z | z.1 ∈ Good ∧ ‖R z.1 (physicalOriginalRow s θ D z.2)‖ < c * β / Real.sqrt s}
  have hE : MeasurableSet E := (measurable_fst hGood).inter
    (physical_projection_trial_measurableSet s θ D R hRMeas _)
  rw [product_event_real_eq_integral_sections μ ν hE]
  have hPoint (ω : Ω) : ν.real {x | (ω, x) ∈ E} ≤ C / Real.sqrt k := by
    by_cases hω : ω ∈ Good
    · have hSet : {x | (ω, x) ∈ E} = {x | ‖R ω (physicalOriginalRow s θ D x)‖ < c * β / Real.sqrt s} := by
        ext x
        simp only [E, Set.mem_ofPred_eq, hω, true_and]
      rw [hSet]
      exact hSmall.projected_row_with_large_normal_count hC hk hs hβ tags θ hθ D (R ω)
        (hGeometry ω hω).1 (hGeometry ω hω).2
    · have hSet : {x | (ω, x) ∈ E} = ∅ := by ext x; simp [E, hω]
      rw [hSet, measureReal_empty]
      exact div_nonneg hC (Real.sqrt_nonneg _)
  have h := integral_mono (section_probability_integrable μ ν hE) (integrable_const _) hPoint
  simpa using h

end PeriodicBands
