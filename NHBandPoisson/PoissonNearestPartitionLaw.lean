module

public import NHBandPoisson.PoissonNearestPartitionWindowFormula
public import NHBandPoisson.BoundedBorelDensityExtension
public import Mathlib.Probability.ConditionalProbability

/-! Exact measures for prescribed coincidences at finitely many
centers, with a density for the position of each distinct group. -/

@[expose] public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ENNReal Classical

namespace NHBandPoisson.PlanarPoissonSample

variable {I J : Type*} [Fintype I]

theorem map_restrict_law_nearestPartitionPositions_eq_withDensity_of_boundedCenters [Countable J]
    (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q) (hCenters : Bornology.IsBounded (range a)) :
    (law.restrict (nearestPartitionEvent a q r)).map (nearestPartitionPositions a r) =
      (volume : Measure (I → ℂ)).withDensity (fun z ↦ ENNReal.ofReal (nearestPartitionDensity a q z)) :=
  map_restrict_eq_withDensity_of_boundedBorel law volume 0 _ (measurable_nearestPartitionPositions a r)
    (measurable_nearestPartitionDensity a q) (nearestPartitionDensity_nonneg a q) (nearestPartitionDensity_le_one a q)
    (fun _ ↦ real_nearestPartition_mem_eq_integral_of_boundedCenters a q r hqr hCenters)

theorem map_restrict_law_nearestPartitionPositions_eq_withDensity [Finite J] (a : J → ℂ) (q : J → I) (r : I → J)
    (hqr : RightInverse r q) :
    (law.restrict (nearestPartitionEvent a q r)).map (nearestPartitionPositions a r) =
      (volume : Measure (I → ℂ)).withDensity (fun z ↦ ENNReal.ofReal (nearestPartitionDensity a q z)) :=
  map_restrict_law_nearestPartitionPositions_eq_withDensity_of_boundedCenters a q r hqr (finite_range a).isBounded

theorem integrable_nearestPartitionDensity_of_boundedCenters [Countable J] (a : J → ℂ) (q : J → I) (r : I → J)
    (hqr : RightInverse r q) (hCenters : Bornology.IsBounded (range a)) : Integrable (nearestPartitionDensity a q) (volume : Measure (I → ℂ)) := by
  refine ⟨(measurable_nearestPartitionDensity a q).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (nearestPartitionDensity_nonneg a q))).mpr ?_⟩
  have h := withDensity_apply (μ := (volume : Measure (I → ℂ)))
    (fun z ↦ ENNReal.ofReal (nearestPartitionDensity a q z)) MeasurableSet.univ
  rw [Measure.restrict_univ, ← map_restrict_law_nearestPartitionPositions_eq_withDensity_of_boundedCenters a q r hqr hCenters] at h
  rw [← h]
  exact measure_lt_top _ _

theorem integrable_nearestPartitionDensity [Finite J] (a : J → ℂ) (q : J → I) (r : I → J)
    (hqr : RightInverse r q) : Integrable (nearestPartitionDensity a q) (volume : Measure (I → ℂ)) :=
  integrable_nearestPartitionDensity_of_boundedCenters a q r hqr (finite_range a).isBounded

theorem real_nearestPartition_mem_eq_integral_of_measurable_of_boundedCenters [Countable J]
    (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q)
    (hCenters : Bornology.IsBounded (range a)) {B : Set (I → ℂ)} (hB : MeasurableSet B) :
    law.real (nearestPartitionEvent a q r ∩ nearestPartitionPositions a r ⁻¹' B) =
      ∫ z in B, nearestPartitionDensity a q z := by
  have h := congrArg (fun μ : Measure (I → ℂ) ↦ (μ B).toReal)
    (map_restrict_law_nearestPartitionPositions_eq_withDensity_of_boundedCenters a q r hqr hCenters)
  simp only [Measure.map_apply (measurable_nearestPartitionPositions a r) hB,
    Measure.restrict_apply ((measurable_nearestPartitionPositions a r) hB), withDensity_apply _ hB] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (nearestPartitionDensity_nonneg a q))
    (measurable_nearestPartitionDensity a q).aestronglyMeasurable, inter_comm]
  exact h

theorem real_nearestPartition_mem_eq_integral_of_measurable [Finite J]
    (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q) {B : Set (I → ℂ)} (hB : MeasurableSet B) :
    law.real (nearestPartitionEvent a q r ∩ nearestPartitionPositions a r ⁻¹' B) =
      ∫ z in B, nearestPartitionDensity a q z :=
  real_nearestPartition_mem_eq_integral_of_measurable_of_boundedCenters a q r hqr (finite_range a).isBounded hB

variable [Finite J]

theorem real_nearestPartitionEvent_eq_integral (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q) :
    law.real (nearestPartitionEvent a q r) = ∫ z, nearestPartitionDensity a q z := by
  simpa only [preimage_univ, inter_univ, setIntegral_univ] using
    real_nearestPartition_mem_eq_integral_of_measurable a q r hqr MeasurableSet.univ

theorem real_nearestPartitionEvent_pos_iff (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q) :
    0 < law.real (nearestPartitionEvent a q r) ↔ (nearestPartitionEligible a q).Nonempty := by
  have hSupport : support (nearestPartitionDensity a q) = nearestPartitionEligible a q := by
    ext z
    by_cases hz : z ∈ nearestPartitionEligible a q <;> simp [nearestPartitionDensity, hz]
  rw [real_nearestPartitionEvent_eq_integral a q r hqr,
    integral_pos_iff_support_of_nonneg (nearestPartitionDensity_nonneg a q)
      (integrable_nearestPartitionDensity a q r hqr), hSupport]
  refine ⟨fun h ↦ ?_, fun h ↦ (isOpen_nearestPartitionEligible a q).measure_pos volume h⟩
  by_contra hN
  rw [not_nonempty_iff_eq_empty.mp hN, measure_empty] at h
  exact (lt_irrefl 0) h

omit [Finite J] in
theorem map_cond_law_nearestPartitionPositions_eq_withDensity_of_boundedCenters [Countable J]
    (a : J → ℂ) (q : J → I) (r : I → J) (hqr : RightInverse r q) (hCenters : Bornology.IsBounded (range a)) :
    (ProbabilityTheory.cond law (nearestPartitionEvent a q r)).map (nearestPartitionPositions a r) =
      (law (nearestPartitionEvent a q r))⁻¹ •
        (volume : Measure (I → ℂ)).withDensity (fun z ↦ ENNReal.ofReal (nearestPartitionDensity a q z)) := by
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_nearestPartitionPositions a r).aemeasurable,
    map_restrict_law_nearestPartitionPositions_eq_withDensity_of_boundedCenters a q r hqr hCenters]

theorem map_cond_law_nearestPartitionPositions_eq_withDensity (a : J → ℂ) (q : J → I) (r : I → J)
    (hqr : RightInverse r q) :
    (ProbabilityTheory.cond law (nearestPartitionEvent a q r)).map (nearestPartitionPositions a r) =
      (law (nearestPartitionEvent a q r))⁻¹ •
        (volume : Measure (I → ℂ)).withDensity (fun z ↦ ENNReal.ofReal (nearestPartitionDensity a q z)) :=
  map_cond_law_nearestPartitionPositions_eq_withDensity_of_boundedCenters a q r hqr (finite_range a).isBounded

end NHBandPoisson.PlanarPoissonSample
