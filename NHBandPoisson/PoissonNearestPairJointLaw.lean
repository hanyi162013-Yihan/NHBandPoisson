module

public import NHBandPoisson.PoissonDistinctNearestPairWindowFormula
public import NHBandPoisson.BoundedBorelDensityExtension
public import NHBandPoisson.PoissonSharedNearestPositionLaw
public import NHBandPoisson.PoissonNearestAtomDistanceProfile

/-! The two nearest positions have a diagonal component given by the
shared location law and a product-area density on distinct positions. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem map_restrict_law_distinctNearestPair_eq_withDensity (a b : ℂ) :
    (law.restrict (distinctNearestPairEvent a b)).map (nearestPairAt a b) =
      (volume : Measure (ℂ × ℂ)).withDensity (fun z ↦ ENNReal.ofReal (distinctNearestPairDensity a b z)) :=
  map_restrict_eq_withDensity_of_boundedBorel law volume (0, 0) _ (measurable_nearestPairAt a b)
    (measurable_distinctNearestPairDensity a b) (distinctNearestPairDensity_nonneg a b)
    (distinctNearestPairDensity_le_one a b) (fun _ ↦ real_distinctNearestPair_mem_eq_integral a b)

theorem integrable_distinctNearestPairDensity (a b : ℂ) :
    Integrable (distinctNearestPairDensity a b) (volume : Measure (ℂ × ℂ)) := by
  refine ⟨(measurable_distinctNearestPairDensity a b).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (distinctNearestPairDensity_nonneg a b))).mpr ?_⟩
  have h := withDensity_apply (μ := (volume : Measure (ℂ × ℂ)))
    (fun z ↦ ENNReal.ofReal (distinctNearestPairDensity a b z)) MeasurableSet.univ
  rw [Measure.restrict_univ, ← map_restrict_law_distinctNearestPair_eq_withDensity] at h
  rw [← h]
  exact measure_lt_top _ _

theorem real_distinctNearestPair_mem_eq_integral_of_measurable (a b : ℂ) {B : Set (ℂ × ℂ)}
    (hB : MeasurableSet B) :
    law.real (distinctNearestPairEvent a b ∩ nearestPairAt a b ⁻¹' B) =
      ∫ z in B, distinctNearestPairDensity a b z := by
  have h := congrArg (fun μ : Measure (ℂ × ℂ) ↦ (μ B).toReal) (map_restrict_law_distinctNearestPair_eq_withDensity a b)
  simp only [Measure.map_apply (measurable_nearestPairAt a b) hB,
    Measure.restrict_apply ((measurable_nearestPairAt a b) hB), withDensity_apply _ hB] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (distinctNearestPairDensity_nonneg a b))
    (measurable_distinctNearestPairDensity a b).aestronglyMeasurable]
  rw [inter_comm]
  exact h

theorem real_distinctNearestPairEvent_eq (a b : ℂ) :
    law.real (distinctNearestPairEvent a b) = 1 - nearestAtomDistanceProbability (dist a b) := by
  let C := {p : State | nearestAtomAt a p = nearestAtomAt b p}
  change law.real Cᶜ = _
  rw [measureReal_compl (measurableSet_eq_fun (measurable_nearestAtomAt a) (measurable_nearestAtomAt b)),
    probReal_univ]
  congr 1
  exact nearestAtomAt_eq_probability_eq_of_distance a b

theorem real_distinctNearestPairEvent_pos {a b : ℂ} (h : a ≠ b) :
    0 < law.real (distinctNearestPairEvent a b) := by
  rw [real_distinctNearestPairEvent_eq]
  exact sub_pos.mpr (nearestAtomDistanceProbability_lt_one (dist_ne_zero.mpr h))

theorem map_cond_law_distinctNearestPair_eq_withDensity (a b : ℂ) :
    (ProbabilityTheory.cond law (distinctNearestPairEvent a b)).map (nearestPairAt a b) =
      (law (distinctNearestPairEvent a b))⁻¹ •
        (volume : Measure (ℂ × ℂ)).withDensity (fun z ↦ ENNReal.ofReal (distinctNearestPairDensity a b z)) := by
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_nearestPairAt a b).aemeasurable,
    map_restrict_law_distinctNearestPair_eq_withDensity]

theorem map_law_nearestPairAt_eq (a b : ℂ) :
    law.map (nearestPairAt a b) =
      (volume : Measure (ℂ × ℂ)).withDensity (fun z ↦ ENNReal.ofReal (distinctNearestPairDensity a b z)) +
      ((volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal (sharedNearestDensity a b z))).map
        (fun z ↦ (z, z)) := by
  let E := distinctNearestPairEvent a b
  let C := {p : State | nearestAtomAt a p = nearestAtomAt b p}
  let F := nearestPairAt a b
  let G := nearestAtomAt a
  let T (z : ℂ) := (z, z)
  have hF : Measurable F := measurable_nearestPairAt a b
  have hG : Measurable G := measurable_nearestAtomAt a
  have hT : Measurable T := measurable_id.prodMk measurable_id
  have hC : MeasurableSet C := measurableSet_eq_fun hG (measurable_nearestAtomAt b)
  have hEC : Eᶜ = C := by ext p; exact not_not
  have hAE : F =ᵐ[law.restrict C] T ∘ G := by
    filter_upwards [ae_restrict_mem hC] with p hp
    exact Prod.ext rfl (show nearestAtomAt b p = nearestAtomAt a p from hp.symm)
  let μ := (volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal (sharedNearestDensity a b z))
  change law.map F = _ + μ.map T
  rw [← Measure.restrict_add_restrict_compl (μ := law) (measurableSet_distinctNearestPairEvent a b),
    Measure.map_add _ _ hF, map_restrict_law_distinctNearestPair_eq_withDensity]
  congr 1
  change (law.restrict Eᶜ).map F = μ.map T
  rw [hEC, Measure.map_congr hAE, ← Measure.map_map hT hG,
    map_restrict_law_nearestAtomAt_eq_withDensity]

end NHBandPoisson.PlanarPoissonSample
