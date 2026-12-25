module

public import NHBandPoisson.BulkCenteredMarkEmpiricalObservation
public import NHBandPoisson.DirectedSegmentSingleSwitch
public import NHBandPoisson.MeasurableNearestTieCount
public import NHBandPoisson.PoissonUniqueSwitchFractionMark

/-! A measurable geometric readout of the sole switch on a segment.
Exact mass matching preserves the conditioning event in both matrix views. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

open PlanarPoissonSample FiniteBorelObservation

set_option synthInstance.maxSize 1024

def uniqueSwitchFractionMarkReadout (r : ℝ) (M : FiniteBorelObservation SegmentSwitchMark) :
    SegmentSwitchMark :=
  unitTimeSwitchMark r (centeredSegmentSwitchMark (singleAtomReadout 0 M))

theorem measurable_uniqueSwitchFractionMarkReadout (r : ℝ) :
    Measurable (uniqueSwitchFractionMarkReadout r) :=
  ((continuous_unitTimeSwitchMark r).comp continuous_centeredSegmentSwitchMark).measurable.comp
    (measurable_singleAtomReadout 0)

def bandUniqueSwitchEvent {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (v : Bool) : Set (BandMatrix W L) :=
  {A | (bandSegmentTieTimes s z r (cutPairView A v)).ncard = 1}

theorem measurableSet_bandUniqueSwitchEvent {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (v : Bool) :
    MeasurableSet (bandUniqueSwitchEvent (W := W) (L := L) s z r v) := by
  have hX (i : Fin (Fintype.card (Site W L))) :
      Measurable (fun A : BandMatrix W L ↦ bandSegmentUnfoldedPoints s z (cutPairView A v) i) :=
    (measurable_pi_apply i).comp ((measurable_unfoldedRingEigenvalues s z).comp (measurable_cutPairView W L v))
  exact (measurableSet_singleton (1:ℕ)).preimage (measurable_ncard_nearestTieTimes_inter_Ioo hX r)

def bandUniqueSwitchFractionMark {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (v : Bool)
    (A : BandMatrix W L) : SegmentSwitchMark :=
  uniqueSwitchFractionMarkReadout r (bandUnfoldedSegmentMarkObservation s z r (cutPairView A v))

theorem measurable_bandUniqueSwitchFractionMark {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (v : Bool) :
    Measurable (bandUniqueSwitchFractionMark (W := W) (L := L) s z r v) :=
  (measurable_uniqueSwitchFractionMarkReadout r).comp
    ((measurable_bandUnfoldedSegmentMarkObservation s z r).comp (measurable_cutPairView W L v))

namespace PlanarPoissonSample

def poissonUniqueSwitchFractionMark (r : ℝ) (p : State) : SegmentSwitchMark :=
  uniqueSwitchFractionMarkReadout r (poissonUnfoldedSegmentMarkObservation r p)

theorem measurable_poissonUniqueSwitchFractionMark (r : ℝ) :
    Measurable (poissonUniqueSwitchFractionMark r) :=
  (measurable_uniqueSwitchFractionMarkReadout r).comp (measurable_poissonUnfoldedSegmentMarkObservation r)

theorem ae_poissonFractionMarkWindow_eq_map_observation (r : ℝ) :
    ∀ᵐ p ∂law, poissonFractionMarkWindow r p =
      ((poissonUnfoldedSegmentMarkObservation r p).finiteMeasure : Measure SegmentSwitchMark).map
        (unitTimeSwitchMark r ∘ centeredSegmentSwitchMark) := by
  filter_upwards [ae_tendsto_radialSpectralPoint_dist_atTop 0] with p hp
  have h := centeredSegmentSwitchObservation_measure_eq_restrict
    (by simpa only [dist_zero_right] using hp) r
  change Measure.map centeredSegmentSwitchMark
    ((poissonUnfoldedSegmentMarkObservation r p).finiteMeasure : Measure SegmentSwitchMark) =
      _ at h
  rw [poissonFractionMarkWindow,poissonLocalCenteredSwitchMeasure,zero_add,poissonCenteredLineSwitchMeasure,← h,
    Measure.map_map (continuous_unitTimeSwitchMark r).measurable continuous_centeredSegmentSwitchMark.measurable]

theorem ae_mem_poissonUniqueSwitchEvent_iff_mass_one (r : ℝ) :
    ∀ᵐ p ∂law, p ∈ poissonUniqueSwitchEvent r ↔
      (poissonUnfoldedSegmentMarkObservation r p).finiteMeasure.mass = 1 := by
  filter_upwards [ae_poissonFractionMarkWindow_eq_map_observation r] with p hp
  change poissonFractionMarkWindow r p univ = 1 ↔ _
  rw [hp,Measure.map_apply ((continuous_unitTimeSwitchMark r).comp
    continuous_centeredSegmentSwitchMark).measurable MeasurableSet.univ,preimage_univ,
    ← FiniteMeasure.ennreal_mass,← ENNReal.coe_one,ENNReal.coe_inj]

theorem ae_poissonFractionMarkWindow_eq_dirac_on_uniqueSwitchEvent (r : ℝ) :
    ∀ᵐ p ∂law, p ∈ poissonUniqueSwitchEvent r →
      poissonFractionMarkWindow r p = Measure.dirac (poissonUniqueSwitchFractionMark r p) := by
  filter_upwards [ae_poissonFractionMarkWindow_eq_map_observation r,
    ae_mem_poissonUniqueSwitchEvent_iff_mass_one r] with p hp he hE
  obtain ⟨m,hm⟩ := directedSegmentSwitchObservation_eq_singleAtom_of_mass_one
    (radialSpectralPoint p) (radialSpectralPoint p) r (he.mp hE)
  change poissonUnfoldedSegmentMarkObservation r p = singleAtom m at hm
  rw [hp,poissonUniqueSwitchFractionMark,hm,uniqueSwitchFractionMarkReadout,
    singleAtomReadout_singleAtom]
  exact Measure.map_dirac' ((continuous_unitTimeSwitchMark r).comp continuous_centeredSegmentSwitchMark).measurable m

def conditionalUniqueSwitchFractionMarkProbability (r : ℝ) : ProbabilityMeasure SegmentSwitchMark :=
  conditionedObservationLaw law (measurable_poissonUniqueSwitchFractionMark r) (poissonUniqueSwitchEvent r)

theorem conditionalUniqueSwitchFractionMarkProbability_toMeasure {r : ℝ}
    (h : law (poissonUniqueSwitchEvent r) ≠ 0) :
    (conditionalUniqueSwitchFractionMarkProbability r : Measure SegmentSwitchMark) =
      conditionalUniqueSwitchFractionMarkLaw r := by
  rw [conditionalUniqueSwitchFractionMarkProbability,conditionedObservationLaw_toMeasure_of_ne_zero _ _ h,
    ← Measure.bind_dirac_eq_map _ (measurable_poissonUniqueSwitchFractionMark r)]
  symm
  apply Measure.bind_congr_right
  exact (ae_cond_of_forall_mem (measurableSet_poissonUniqueSwitchEvent r) (fun _ hp ↦ hp)).mp
    ((ae_poissonFractionMarkWindow_eq_dirac_on_uniqueSwitchEvent r).filter_mono cond_absolutelyContinuous.ae_le)

theorem tendsto_conditionalUniqueSwitchFractionMarkProbability :
    Tendsto conditionalUniqueSwitchFractionMarkProbability (𝓝[>] (0:ℝ))
      (𝓝 uniformSwitchFractionMarkProbability) := by
  apply Filter.tendsto_iff_seq_tendsto.mpr
  intro r hr
  apply tendsto_probabilityMeasure_of_tendsto_of_eventVariation
    (conditionalUniqueSwitchFractionMarkProbability ∘ r)
    (fun _ : ℕ ↦ uniformSwitchFractionMarkProbability) _ tendsto_const_nhds
  intro ε hε
  filter_upwards [hr.eventually (Metric.tendstoUniformly_iff.mp tendstoUniformly_conditionalUniqueSwitchFractionMarkLaw ε hε),
    hr.eventually eventually_poissonUniqueSwitchEvent_ne_zero] with n hn he B hB
  change |(conditionalUniqueSwitchFractionMarkProbability (r n) : Measure SegmentSwitchMark).real B -
    (uniformSwitchFractionMarkProbability : Measure SegmentSwitchMark).real B| < ε
  rw [conditionalUniqueSwitchFractionMarkProbability_toMeasure he]
  simpa only [Real.dist_eq,abs_sub_comm] using hn ⟨B,hB⟩

end PlanarPoissonSample

end NHBandPoisson
