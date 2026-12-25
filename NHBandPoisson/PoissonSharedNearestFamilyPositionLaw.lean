module

public import NHBandPoisson.PoissonSharedNearestFamilyDensity
public import Mathlib.Probability.ConditionalProbability

/-! A bounded center family has positive common-nearest probability.
Its conditional location is obtained by normalizing the shared density. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem real_sharedNearestFamilyEvent_pos {I : Type*} [Countable I]
    (c : I → ℂ) (i₀ : I) (hC : Bornology.IsBounded (range c)) :
    0 < law.real (sharedNearestFamilyEvent c i₀) := by
  rw [real_sharedNearestFamilyEvent_eq_integral c i₀ hC]
  have hPos (z : ℂ) : 0 < sharedNearestFamilyDensity c z := Real.exp_pos _
  apply (integral_pos_iff_support_of_nonneg (fun z ↦ (hPos z).le)
    (integrable_sharedNearestFamilyDensity c i₀ hC)).mpr
  have hS : Function.support (sharedNearestFamilyDensity c) = univ := by
    ext z
    exact iff_of_true (hPos z).ne' (mem_univ z)
  rw [hS]
  exact isOpen_univ.measure_pos volume (Set.univ_nonempty (α := ℂ))

theorem map_restrict_law_sharedNearestFamilyEvent_eq_withDensity {I : Type*} [Countable I]
    (c : I → ℂ) (i₀ : I) (hC : Bornology.IsBounded (range c)) :
    (law.restrict (sharedNearestFamilyEvent c i₀)).map (nearestAtomAt (c i₀)) =
      (volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal (sharedNearestFamilyDensity c z)) := by
  ext B hB
  rw [Measure.map_apply (measurable_nearestAtomAt (c i₀)) hB,
    Measure.restrict_apply ((measurable_nearestAtomAt (c i₀)) hB), inter_comm,
    withDensity_apply _ hB]
  let D := sharedNearestFamilyEvent c i₀ ∩ (nearestAtomAt (c i₀)) ⁻¹' B
  have hInt : Integrable (sharedNearestFamilyDensity c) (volume.restrict B) :=
    (integrable_sharedNearestFamilyDensity c i₀ hC).restrict
  have hNonneg : 0 ≤ᵐ[volume.restrict B] sharedNearestFamilyDensity c :=
    ae_of_all _ fun z ↦ Real.exp_nonneg _
  have hFinite := (hasFiniteIntegral_iff_ofReal hNonneg).mp hInt.2
  have h := real_sharedNearestFamily_mem_eq_integral_of_measurable c i₀ hC hB
  rw [integral_eq_lintegral_of_nonneg_ae hNonneg hInt.aestronglyMeasurable] at h
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top law D) hFinite.ne).mp h

theorem map_cond_law_sharedNearestFamilyEvent_eq_withDensity {I : Type*} [Countable I]
    (c : I → ℂ) (i₀ : I) (hC : Bornology.IsBounded (range c)) :
    (ProbabilityTheory.cond law (sharedNearestFamilyEvent c i₀)).map (nearestAtomAt (c i₀)) =
      (law (sharedNearestFamilyEvent c i₀))⁻¹ •
        (volume : Measure ℂ).withDensity (fun z ↦ ENNReal.ofReal (sharedNearestFamilyDensity c z)) := by
  rw [ProbabilityTheory.cond, Measure.map_smul _ (measurable_nearestAtomAt (c i₀)).aemeasurable,
    map_restrict_law_sharedNearestFamilyEvent_eq_withDensity c i₀ hC]

end NHBandPoisson.PlanarPoissonSample
