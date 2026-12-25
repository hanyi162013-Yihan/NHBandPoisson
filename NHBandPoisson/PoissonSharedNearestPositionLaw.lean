module

public import NHBandPoisson.PoissonSharedNearestDensity
public import Mathlib.Probability.ConditionalProbability

/-! The shared position has the void-probability density. Normalizing
its mass gives the position law conditional on a coincidence. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem map_restrict_law_nearestAtomAt_eq_withDensity (a b : ℂ) :
    (law.restrict {p | nearestAtomAt a p = nearestAtomAt b p}).map (nearestAtomAt a) =
      (volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal (sharedNearestDensity a b z)) := by
  ext B hB
  rw [Measure.map_apply (measurable_nearestAtomAt a) hB, Measure.restrict_apply ((measurable_nearestAtomAt a) hB),
    withDensity_apply _ hB]
  let D := {p | nearestAtomAt a p = nearestAtomAt b p ∧ nearestAtomAt a p ∈ B}
  have hD : (nearestAtomAt a) ⁻¹' B ∩ {p | nearestAtomAt a p = nearestAtomAt b p} = D := by
    ext p
    exact and_comm
  rw [hD]
  have hInt : Integrable (sharedNearestDensity a b) (volume.restrict B) :=
    (integrable_sharedNearestDensity a b).restrict
  have hNonneg : 0 ≤ᵐ[volume.restrict B] sharedNearestDensity a b :=
    ae_of_all _ fun z ↦ Real.exp_nonneg _
  have hFinite := (hasFiniteIntegral_iff_ofReal hNonneg).mp hInt.2
  have h := real_sharedNearest_mem_eq_integral_of_measurable a b hB
  rw [integral_eq_lintegral_of_nonneg_ae hNonneg hInt.aestronglyMeasurable] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top law D) hFinite.ne).mp h

theorem map_cond_law_nearestAtomAt_eq_withDensity (a b : ℂ) :
    (ProbabilityTheory.cond law {p | nearestAtomAt a p = nearestAtomAt b p}).map (nearestAtomAt a) =
      (law {p | nearestAtomAt a p = nearestAtomAt b p})⁻¹ •
        (volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal (sharedNearestDensity a b z)) := by
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_nearestAtomAt a).aemeasurable, map_restrict_law_nearestAtomAt_eq_withDensity]

theorem nearestAtomDistanceProbability_eq_integral (r : ℝ) :
    nearestAtomDistanceProbability r = ∫ z, sharedNearestDensity 0 (r : ℂ) z :=
  nearestAtomAt_eq_probability_eq_integral 0 (r : ℂ)

end NHBandPoisson.PlanarPoissonSample
