module

public import NHBandPoisson.PoissonCenteredSwitchMarkProbability

/-! The expected time and mark measure on an affine segment is the
restriction of the stationary intensity to the segment interior. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal

namespace NHBandPoisson

set_option synthInstance.maxSize 1024

theorem injective_centeredSegmentSwitchMark : Injective centeredSegmentSwitchMark := by
  intro p q h
  have hTime := congrArg (fun m : SegmentSwitchMark ↦ m.1) h
  change p.1 = q.1 at hTime
  have hLeft := congrArg (fun m : SegmentSwitchMark ↦ m.2.1) h
  change p.2.1-(p.1:ℂ) = q.2.1-(q.1:ℂ) at hLeft
  have hRight := congrArg (fun m : SegmentSwitchMark ↦ m.2.2) h
  change p.2.2-(p.1:ℂ) = q.2.2-(q.1:ℂ) at hRight
  rw [hTime] at hLeft hRight
  exact Prod.ext hTime (Prod.ext (sub_left_inj.mp hLeft) (sub_left_inj.mp hRight))

theorem centeredSegmentSwitchObservation_measure_eq_restrict {x : ℕ → ℂ}
    (hX : Tendsto (fun j ↦ ‖x j‖) atTop atTop) (r : ℝ) :
    ((centeredSegmentSwitchObservation x r).finiteMeasure : Measure SegmentSwitchMark) =
      (centeredLineSwitchCountingMeasure x).restrict (Prod.fst ⁻¹' Ioo 0 r) := by
  obtain ⟨n,hn⟩ := exists_nat_gt r
  have hSub : (Ioo 0 r : Set ℝ) ⊆ Icc (-(n:ℝ)) n := by
    intro t ht
    exact ⟨(neg_nonpos.mpr (Nat.cast_nonneg _)).trans ht.1.le,ht.2.le.trans hn.le⟩
  have hFin := (finite_centeredLineSwitchMarks_time_Icc hX n).subset
    (inter_subset_inter_left _ (preimage_mono hSub))
  have hSet := centeredLineSwitchMarks_inter_time_Ioo x r
  have hRawFin : (directedSegmentSwitchMarks x x r).Finite :=
    (finite_image_iff injective_centeredSegmentSwitchMark.injOn).mp
      (hSet ▸ inter_comm (Prod.fst ⁻¹' Ioo 0 r) (centeredLineSwitchMarks x) ▸ hFin)
  let M := Measure.count.restrict (directedSegmentSwitchMarks x x r)
  have : IsFiniteMeasure M := ⟨by
    change (Measure.count.restrict (directedSegmentSwitchMarks x x r)) univ < ∞
    rw [Measure.restrict_apply_univ,Measure.count_apply_finite _ hRawFin]
    exact ENNReal.natCast_lt_top _⟩
  change (finiteOrZeroMeasure M : Measure SegmentSwitchMark).map centeredSegmentSwitchMark = _
  rw [finiteOrZeroMeasure_coe]
  change M.map centeredSegmentSwitchMark = (centeredLineSwitchCountingMeasure x).restrict _
  rw [show M = Measure.count.restrict (directedSegmentSwitchMarks x x r) from rfl,
    map_count_restrict_of_injective continuous_centeredSegmentSwitchMark.measurable injective_centeredSegmentSwitchMark,
    ← hSet,centeredLineSwitchCountingMeasure,Measure.restrict_restrict (measurable_fst measurableSet_Ioo),inter_comm]

namespace PlanarPoissonSample

def expectedPoissonAffineCenteredSwitchMeasure (a u : ℂ) (r : ℝ) : Measure SegmentSwitchMark :=
  law.bind (fun p ↦ (poissonAffineCenteredSwitchObservation a u r p).finiteMeasure)

theorem expectedPoissonAffineCenteredSwitchMeasure_eq (a u : ℂ) (hu : ‖u‖ = 1) (r : ℝ) :
    expectedPoissonAffineCenteredSwitchMeasure a u r =
      ((volume : Measure ℝ).restrict (Ioo 0 r)).prod poissonCenteredSwitchMarkIntensity := by
  rw [Measure.restrict_prod_eq_prod_univ,← expectedPoissonCenteredLineSwitchMeasure_prod,Set.prod_eq,
    preimage_univ,inter_univ]
  ext B hB
  let g (M : FiniteBorelObservation SegmentSwitchMark) := (M.finiteMeasure : Measure SegmentSwitchMark) B
  have hg : Measurable g := (Measure.measurable_coe hB).comp
    (LocallyFiniteBorelObservation.measurable_measure.comp FiniteBorelObservation.continuous_finite.measurable)
  have hf := measurable_poissonAffineCenteredSwitchObservation a u r
  have hMeasure : Measurable (fun p ↦
      ((poissonAffineCenteredSwitchObservation a u r p).finiteMeasure : Measure SegmentSwitchMark)) :=
    LocallyFiniteBorelObservation.measurable_measure.comp (FiniteBorelObservation.continuous_finite.measurable.comp hf)
  change law.bind (fun p ↦ (poissonAffineCenteredSwitchObservation a u r p).finiteMeasure) B = _
  rw [Measure.bind_apply hB hMeasure.aemeasurable,
    Measure.restrict_apply hB,
    expectedPoissonCenteredLineSwitchMeasure_apply (hB.inter (measurable_fst measurableSet_Ioo))]
  change (∫⁻ p, g (poissonAffineCenteredSwitchObservation a u r p) ∂law) = _
  rw [← lintegral_map hg hf,map_law_poissonAffineCenteredSwitchObservation a u hu,
    lintegral_map hg (measurable_centeredSegmentSwitchObservation measurable_radialSpectralPoint r)]
  apply lintegral_congr_ae
  filter_upwards [ae_tendsto_radialSpectralPoint_dist_atTop 0] with p hp
  change ((centeredSegmentSwitchObservation (radialSpectralPoint p) r).finiteMeasure : Measure SegmentSwitchMark) B = _
  rw [centeredSegmentSwitchObservation_measure_eq_restrict (by simpa only [dist_zero_right] using hp),
    Measure.restrict_apply hB]
  rfl

end PlanarPoissonSample

end NHBandPoisson
