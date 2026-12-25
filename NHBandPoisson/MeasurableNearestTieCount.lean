module

public import NHBandPoisson.MeasurableFiniteNearestTieTimes
public import NHBandPoisson.MeasurableSegmentSwitchMeasure

/-! The actual geometric tie count is measurable on finite arrays,
including the zero convention for infinite degeneracies. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem measurable_ncard_nearestTieTimes_inter_Ioo {Ω I : Type*} [MeasurableSpace Ω]
    [Finite I] [LinearOrder I] [Encodable I] {X : Ω → I → ℂ}
    (hX : ∀ i, Measurable (fun p ↦ X p i)) (r : ℝ) :
    Measurable (fun p ↦ (nearestTieTimes (X p) ∩ Ioo 0 r).ncard) := by
  let E := {p | (nearestTieTimes (X p) ∩ Ioo 0 r).Finite}
  let M (p : Ω) : Measure ℝ := segmentSwitchFiniteMeasure (X p) r
  let C (p : Ω) := ⌊(M p univ).toReal⌋₊
  have hM : Measurable M := measurable_subtype_coe.comp (measurable_segmentSwitchFiniteMeasure hX r)
  have hC : Measurable C :=
    Nat.measurable_floor.comp ((Measure.measurable_coe MeasurableSet.univ).comp hM).ennreal_toReal
  have hE : MeasurableSet E := measurableSet_finite_nearestTieTimes_inter_Ioo hX r
  have he (p : Ω) : (nearestTieTimes (X p) ∩ Ioo 0 r).ncard = E.indicator C p := by
    by_cases h : p ∈ E
    · rw [indicator_of_mem h]
      have hFin : (nearestTieTimes (X p) ∩ Ioo 0 r).Finite := h
      have hRaw : (segmentPairTime (X p) '' segmentProperTiePairs (X p) r).Finite :=
        hFin.subset (image_segmentProperTiePairs_subset (X p) r)
      change _ = ⌊((segmentSwitchFiniteMeasure (X p) r : Measure ℝ) univ).toReal⌋₊
      rw [segmentSwitchFiniteMeasure_coe_of_finite_image _ _ hRaw,Measure.restrict_apply_univ,
        image_segmentProperTiePairs_eq_of_finite (X p) r hFin,Measure.count_apply hFin.measurableSet,
        ← hFin.cast_ncard_eq]
      simp
    · rw [indicator_of_notMem h]
      exact Set.Infinite.ncard h
  simp_rw [he]
  exact hC.indicator hE

end NHBandPoisson
