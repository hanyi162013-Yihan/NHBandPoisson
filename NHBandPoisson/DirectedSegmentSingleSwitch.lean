module

public import NHBandPoisson.DirectedSegmentSwitchObservation
public import NHBandPoisson.FiniteObservationSingleAtom

/-! A directed segment observation with mass one is the unit mass at
its only marked switch. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

set_option synthInstance.maxSize 1024

theorem directedSegmentSwitchObservation_eq_singleAtom_of_mass_one {I : Type*} [Countable I]
    (x y : I → ℂ) (r : ℝ) (hOne : (directedSegmentSwitchObservation x y r).finiteMeasure.mass = 1) :
    ∃ m, directedSegmentSwitchObservation x y r = FiniteBorelObservation.singleAtom m := by
  let S := directedSegmentSwitchMarks x y r
  let M := Measure.count.restrict S
  have hS : MeasurableSet S := by
    rw [show S = directedSegmentSwitchMarks x y r from rfl,directedSegmentSwitchMarks_eq_image]
    exact ((Set.to_countable _).image _).measurableSet
  change (finiteOrZeroMeasure M).mass = 1 at hOne
  have : IsFiniteMeasure M := by
    by_contra h
    simp [finiteOrZeroMeasure,h] at hOne
  have hCount := congrArg (fun a : ℝ≥0 ↦ (a : ℝ≥0∞)) hOne
  rw [FiniteMeasure.ennreal_mass,finiteOrZeroMeasure_coe,ENNReal.coe_one] at hCount
  change (Measure.count.restrict S) univ = 1 at hCount
  rw [Measure.restrict_apply_univ,Measure.count_apply hS] at hCount
  have hCard : S.encard = 1 := by exact_mod_cast hCount
  obtain ⟨m,hm⟩ := Set.encard_eq_one.mp hCard
  refine ⟨m,FiniteBorelObservation.isEmbedding_finiteMeasure.injective
    (FiniteMeasure.toMeasure_injective ?_)⟩
  change (finiteOrZeroMeasure M : Measure SegmentSwitchMark) = Measure.dirac m
  rw [finiteOrZeroMeasure_coe,show M = Measure.count.restrict S from rfl,hm,
    Measure.restrict_singleton,Measure.count_singleton,one_smul]

end NHBandPoisson
