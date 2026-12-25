module

public import NHBandPoisson.UnitIntervalHitReflection
public import NHBandPoisson.PoissonSwitchBrownianDyadicReflection
public import NHBandPoisson.WeakObservationLawStability

/-! The Brownian switch path law is invariant under first-hit reflection.
This follows from invariance of dyadic reflections and uniform
convergence of the reflected paths. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem measurePreserving_brownian_of_tendsto
    {R : ℕ → C(unitInterval, ℝ) → C(unitInterval, ℝ)}
    {T : C(unitInterval, ℝ) → C(unitInterval, ℝ)} (hT : Measurable T)
    (hR : ∀ n, MeasurePreserving (R n) (poissonSwitchBrownianPathLaw : Measure _)
      (poissonSwitchBrownianPathLaw : Measure _))
    (hLim : ∀ f, Tendsto (fun n ↦ R n f) atTop (𝓝 (T f))) :
    MeasurePreserving T (poissonSwitchBrownianPathLaw : Measure _) (poissonSwitchBrownianPathLaw : Measure _) := by
  let Q := poissonSwitchBrownianPathLaw
  have hLaw := tendsto_observationLaw_of_ae_tendsto (Q : Measure _)
    (fun n ↦ (hR n).measurable) hT (ae_of_all _ hLim)
  have hEach (n : ℕ) : observationLaw (Q : Measure _) (hR n).measurable = Q :=
    ProbabilityMeasure.toMeasure_injective (hR n).map_eq
  simp only [hEach] at hLaw
  have hEq : observationLaw (Q : Measure _) hT = Q := tendsto_nhds_unique hLaw tendsto_const_nhds
  exact ⟨hT,congrArg ProbabilityMeasure.toMeasure hEq⟩

theorem measurePreserving_poissonSwitchBrownianPathLaw_reflectFirstAbove (a : ℝ) :
    MeasurePreserving (unitIntervalReflectFirstAbove a) (poissonSwitchBrownianPathLaw : Measure _)
      (poissonSwitchBrownianPathLaw : Measure _) :=
  measurePreserving_brownian_of_tendsto (measurable_unitIntervalReflectFirstAbove a)
    (fun n ↦ measurePreserving_poissonSwitchBrownianPathLaw_unitDyadicReflectPath n a)
    (tendsto_unitDyadicReflectPath a)

theorem measurePreserving_poissonSwitchBrownianPathLaw_reflectFirstHit (a : ℝ) :
    MeasurePreserving (unitIntervalReflectFirstHit a) (poissonSwitchBrownianPathLaw : Measure _)
      (poissonSwitchBrownianPathLaw : Measure _) := by
  obtain ⟨A,hA,hBelow⟩ := exists_unitInterval_hit_approximating_levels a
  exact measurePreserving_brownian_of_tendsto (measurable_unitIntervalReflectFirstHit a)
    (fun n ↦ measurePreserving_poissonSwitchBrownianPathLaw_reflectFirstAbove (A n))
    (tendsto_unitIntervalReflectFirstAbove hA hBelow)

end NHBandPoisson.PlanarPoissonSample
