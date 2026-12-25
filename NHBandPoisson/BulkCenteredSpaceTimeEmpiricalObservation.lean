module

public import NHBandPoisson.BulkCenteredMarkEmpiricalObservation
public import NHBandPoisson.PoissonCenteredSpaceTimeLimit

/-! The fixed-length marked eigenvalue observation also records the
switch fraction and shares the same coupled Poisson limit. -/

@[expose] public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

open PlanarPoissonSample

set_option synthInstance.maxSize 1024

def bandCenteredSpaceTimeEmpiricalObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ)
    (A : BandMatrix W L) : FiniteBorelObservation SegmentSwitchMark :=
  scaledCenteredSwitchObservation r (unitTimeSwitchMark r) (bandUnfoldedSegmentMarkObservation s z r A)

def poissonCenteredSpaceTimeEmpiricalObservation (r : ℝ) (p : State) : FiniteBorelObservation SegmentSwitchMark :=
  scaledCenteredSwitchObservation r (unitTimeSwitchMark r) (poissonUnfoldedSegmentMarkObservation r p)

theorem measurable_bandCenteredSpaceTimeEmpiricalObservation {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandCenteredSpaceTimeEmpiricalObservation (W := W) (L := L) s z r) :=
  (continuous_scaledCenteredSwitchObservation r (continuous_unitTimeSwitchMark r)).measurable.comp
    (measurable_bandUnfoldedSegmentMarkObservation s z r)

theorem measurable_poissonCenteredSpaceTimeEmpiricalObservation (r : ℝ) :
    Measurable (poissonCenteredSpaceTimeEmpiricalObservation r) :=
  (continuous_scaledCenteredSwitchObservation r (continuous_unitTimeSwitchMark r)).measurable.comp
    (measurable_poissonUnfoldedSegmentMarkObservation r)

theorem poissonCenteredSpaceTimeEmpiricalObservation_finiteMeasure_eq {p : State}
    (hP : Tendsto (fun j ↦ ‖radialSpectralPoint p j‖) atTop atTop) (r : ℝ) :
    (poissonCenteredSpaceTimeEmpiricalObservation r p).finiteMeasure = poissonCenteredSpaceTimeEmpiricalMeasure r p :=
  poisson_scaledCenteredSwitchObservation_finiteMeasure_eq hP r (unitTimeSwitchMark r)

theorem ae_tendsto_poissonCenteredSpaceTimeEmpiricalObservation :
    ∀ᵐ p ∂law, Tendsto (fun r : ℝ ↦ poissonCenteredSpaceTimeEmpiricalObservation r p) atTop
      (𝓝 (⟨centeredSwitchSpaceTimeIntensity⟩ : FiniteBorelObservation SegmentSwitchMark)) := by
  filter_upwards [ae_tendsto_poissonCenteredSpaceTimeEmpiricalMeasure,ae_tendsto_radialSpectralPoint_dist_atTop 0]
    with p hp hP
  apply FiniteBorelObservation.isEmbedding_finiteMeasure.isInducing.tendsto_nhds_iff.mpr
  apply hp.congr
  intro r
  exact (poissonCenteredSpaceTimeEmpiricalObservation_finiteMeasure_eq
    (by simpa only [dist_zero_right] using hP) r).symm

theorem ae_bandCenteredSpaceTimeEmpiricalObservation_on_orderedCoupling
    (W L : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (P : Measure ((State × ℝ) × (∀ n, BandMatrix (W n) (L n))))
    (hTarget : P.map Prod.fst = law.prod openUnitUniform)
    (hAS : ∀ᵐ p ∂P, ∀ v : Bool,
      Tendsto (fun n ↦ rankedUnfoldedBandSpectrum (s n) (z n) (cutPairView (p.2 n) v))
        atTop (𝓝 (radialSpectralPoint p.1.1)))
    {r : ℝ} (hr : 0 < r) :
    ∀ᵐ p ∂P, Tendsto (fun n v ↦ bandCenteredSpaceTimeEmpiricalObservation (s n) (z n) r (cutPairView (p.2 n) v))
      atTop (𝓝 (fun _ : Bool ↦ poissonCenteredSpaceTimeEmpiricalObservation r p.1.1)) :=
  ae_bandUnfoldedSegmentMarkObservation_postprocess_on_orderedCoupling W L s z hN P hTarget hAS hr
    (scaledCenteredSwitchObservation r (unitTimeSwitchMark r))
    (continuous_scaledCenteredSwitchObservation r (continuous_unitTimeSwitchMark r))

theorem bandCenteredSpaceTimeEmpiricalObservation_map_snd {W L : ℕ}
    (s : ℝ) (z : ℂ) (r : ℝ) (A : BandMatrix W L) :
    (bandCenteredSpaceTimeEmpiricalObservation s z r A).finiteMeasure.map Prod.snd =
      (bandCenteredMarkEmpiricalObservation s z r A).finiteMeasure := by
  apply FiniteMeasure.toMeasure_injective
  let M := (bandUnfoldedSegmentMarkObservation s z r A).finiteMeasure.map centeredSegmentSwitchMark
  let c := (1/r:ℝ).toNNReal
  change ((c • M.map (unitTimeSwitchMark r)).map Prod.snd : Measure (ℂ × ℂ)) =
    (c • M.map Prod.snd : FiniteMeasure (ℂ × ℂ)).toMeasure
  rw [FiniteMeasure.toMeasure_map,FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_smul,
    FiniteMeasure.toMeasure_map,FiniteMeasure.toMeasure_map,Measure.map_smul c measurable_snd.aemeasurable,
    Measure.map_map measurable_snd (continuous_unitTimeSwitchMark r).measurable]
  rfl

theorem centeredSwitchSpaceTimeIntensity_map_snd :
    centeredSwitchSpaceTimeIntensity.map Prod.snd = poissonCenteredSwitchMarkIntensityFinite := by
  apply FiniteMeasure.toMeasure_injective
  change (openUnitUniform.prod poissonCenteredSwitchMarkIntensity).map Prod.snd = poissonCenteredSwitchMarkIntensity
  rw [Measure.map_snd_prod,measure_univ,one_smul]

end NHBandPoisson
