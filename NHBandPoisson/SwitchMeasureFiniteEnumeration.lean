module

public import NHBandPoisson.MeasurableSegmentSwitchMeasure
public import NHBandPoisson.FiniteObservationVagueTopology

/-! A finite injective enumeration of switch times represents the
counting measure as a finite sum of Dirac masses. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

theorem count_restrict_range_eq_sum_dirac {I Y : Type*} [Fintype I]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {f : I → Y}
    (hf : Injective f) : Measure.count.restrict (range f) = ∑ i, Measure.dirac (f i) := by
  ext B hB
  have hK : (range f).Finite := finite_range f
  rw [← Measure.sum_fintype,Measure.restrict_apply hB,Measure.sum_apply _ hB,
    Measure.count_apply (hB.inter hK.measurableSet)]
  simp_rw [Measure.dirac_apply' _ hB]
  change ((B ∩ range f).encard : ℝ≥0∞) = ∑' i, (f ⁻¹' B).indicator (fun _ ↦ 1) i
  rw [← tsum_subtype (f ⁻¹' B) (fun _ ↦ (1 : ℝ≥0∞)),ENNReal.tsum_set_one,
    ← image_preimage_eq_inter_range,hf.encard_image]

theorem segmentSwitchFiniteMeasure_eq_sum_dirac {I E : Type*} [LinearOrder I] [Fintype E]
    (x : I → ℂ) (r : ℝ) {T : E → ℝ} (hT : Injective T)
    (hRange : segmentPairTime x '' segmentProperTiePairs x r = range T) :
    (segmentSwitchFiniteMeasure x r : Measure ℝ) = ∑ e, Measure.dirac (T e) := by
  rw [segmentSwitchFiniteMeasure_coe_of_finite_image x r (hRange ▸ finite_range T),
    hRange,count_restrict_range_eq_sum_dirac hT]

def segmentSwitchObservation {I : Type*} [LinearOrder I] (x : I → ℂ) (r : ℝ) :
    FiniteBorelObservation ℝ :=
  ⟨segmentSwitchFiniteMeasure x r⟩

theorem measurable_segmentSwitchObservation {Ω I : Type*} [MeasurableSpace Ω] [LinearOrder I] [Encodable I]
    {X : Ω → I → ℂ} (hX : ∀ i, Measurable (fun p ↦ X p i)) (r : ℝ) :
    Measurable (fun p ↦ segmentSwitchObservation (X p) r) := by
  apply FiniteBorelObservation.measurable_of_measurable_underlying_measure
  exact measurable_subtype_coe.comp (measurable_segmentSwitchFiniteMeasure hX r)

theorem segmentSwitchObservation_eq_ofAtoms {I E : Type*} [LinearOrder I] [Fintype E]
    (x : I → ℂ) (r : ℝ) {T : E → ℝ} (hT : Injective T)
    (hRange : segmentPairTime x '' segmentProperTiePairs x r = range T) :
    segmentSwitchObservation x r = FiniteBorelObservation.ofAtoms Finset.univ T := by
  apply FiniteBorelObservation.isEmbedding_finiteMeasure.injective
  apply FiniteMeasure.toMeasure_injective
  exact segmentSwitchFiniteMeasure_eq_sum_dirac x r hT hRange

end NHBandPoisson
