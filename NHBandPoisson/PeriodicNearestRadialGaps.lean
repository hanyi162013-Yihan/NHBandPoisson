module

public import NHBandPoisson.PeriodicNearestArrivalLaw
public import NHBandPoisson.PoissonRadialGapLaw

/-! The full sequence of near-center radial-area spacings
converges jointly with the ordered block locations. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function
open scoped Topology

namespace NHBandPoisson

abbrev RadialGapsAndLocations := (ℕ → ℝ) × (ℕ → ℝ)

def radialGapsAndLocations (maximizer b : Bool) (p : OrderedMarkedPoints) : RadialGapsAndLocations :=
  (radialAreaDifferences (fun j ↦ (nearestAreaAndLocation j maximizer b p).1),
    fun j ↦ (nearestAreaAndLocation j maximizer b p).2)

theorem continuous_radialGapsAndLocations (maximizer b : Bool) :
    Continuous (radialGapsAndLocations maximizer b) :=
  (continuous_radialAreaDifferences.comp (continuous_pi fun j ↦ continuous_fst.comp
    (continuous_nearestAreaAndLocation j maximizer b))).prodMk
    (continuous_pi fun j ↦ continuous_snd.comp (continuous_nearestAreaAndLocation j maximizer b))

def independentRadialGapsAndLocationsLaw : ProbabilityMeasure RadialGapsAndLocations := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact ⟨(Measure.infinitePi (fun _ : ℕ ↦ expMeasure 1)).prod
    (Measure.infinitePi (fun _ : ℕ ↦ uniformBlockLocationLaw)), inferInstance⟩

def BulkPeriodicNearestRadialGapLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) → ∀ (maximizer b : Bool),
      let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
      Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
        ((continuous_radialGapsAndLocations maximizer b).measurable.comp
          (measurable_periodicOrderedMarkedPoints (s n) (z n)))) atTop (𝓝 independentRadialGapsAndLocationsLaw)

theorem bulkPeriodicNearestRadialGapLaw_of_markedLaw
    (hLaw : BulkPeriodicNearestMarkedLaw) : BulkPeriodicNearestRadialGapLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz m b s
  let f := radialGapsAndLocations m b
  have hf : Continuous f := continuous_radialGapsAndLocations m b
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun n ↦ observationLaw (matrixLaw (W n) (L n)) (measurable_periodicOrderedMarkedPoints (s n) (z n)))
    (observationLaw MarkedPoissonSample.law measurable_poissonOrderedMarkedPoints)
    (hLaw δ hδ hδ' W L hW hL hN hScale z hz) hf
  have hSource n :
      (observationLaw (matrixLaw (W n) (L n)) (measurable_periodicOrderedMarkedPoints (s n) (z n))).map f =
        observationLaw (matrixLaw (W n) (L n)) (hf.measurable.comp
          (measurable_periodicOrderedMarkedPoints (s n) (z n))) := by
    apply ProbabilityMeasure.toMeasure_injective
    exact Measure.map_map hf.measurable (measurable_periodicOrderedMarkedPoints (s n) (z n))
  have hTarget : (observationLaw MarkedPoissonSample.law measurable_poissonOrderedMarkedPoints).map f =
      independentRadialGapsAndLocationsLaw := by
    apply ProbabilityMeasure.toMeasure_injective
    change (MarkedPoissonSample.law.map poissonOrderedMarkedPoints).map f = _
    rw [Measure.map_map hf.measurable measurable_poissonOrderedMarkedPoints]
    exact MarkedPoissonSample.map_law_radialAreaGaps_and_locations
  simpa only [hSource, hTarget] using h

end NHBandPoisson
