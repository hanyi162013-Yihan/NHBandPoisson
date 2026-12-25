module

public import NHBandPoisson.OrderedProfileWindowMembership
public import NHBandPoisson.PeriodicOrderedSampledAnchorProfileLaw

/-! The full ordered sequence of unfolded eigenvalues is a continuous
projection of the Poisson limit for the sampled-anchor profiles. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def periodicOrderedSpectralGeometry {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site W L))]
    (s : ℝ) (z : ℂ) (A : BandMatrix W L) : ℕ → ℂ :=
  fun q ↦ (periodicNearestMarkedPoint false false s z A (rankIndexWithFallback (Fintype.card (Site W L)) q).val).1

theorem measurable_periodicOrderedSpectralGeometry {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site W L))]
    (s : ℝ) (z : ℂ) : Measurable (periodicOrderedSpectralGeometry (W := W) (L := L) s z) :=
  Measurable.of_eval fun q ↦ measurable_fst.comp (measurable_periodicNearestMarkedPoint false false s z (rankIndexWithFallback (Fintype.card (Site W L)) q).val)

theorem periodicOrderedSpectralGeometry_unitary {W L : ℕ} [NeZero L] [NeZero (Fintype.card (Site W L))]
    (s : ℝ) (z : ℂ) (U : BlockUnitaryFamily W L) (A : BandMatrix W L) :
    periodicOrderedSpectralGeometry s z (unitaryBlockConjugation U A) = periodicOrderedSpectralGeometry s z A := by
  funext q
  let r := rankIndexWithFallback (Fintype.card (Site W L)) q
  change (periodicNearestMarkedPoint false false s z (unitaryBlockConjugation U A) r.val).1 =
    (periodicNearestMarkedPoint false false s z A r.val).1
  rw [periodicNearestMarkedPoint_eq_radialRankLineIndex, periodicNearestMarkedPoint_eq_radialRankLineIndex,
    periodicRadialRankLineIndex_unitaryBlockConjugation, periodicLocationPoints_fst_unitaryBlockConjugation]

def poissonOrderedSpectralGeometry (x : MarkedPoissonSample.State) : ℕ → ℂ :=
  fun q ↦ (MarkedPoissonSample.nearestMarkedPoint x q).1

theorem measurable_poissonOrderedSpectralGeometry : Measurable poissonOrderedSpectralGeometry :=
  Measurable.of_eval fun q ↦ measurable_fst.comp (MarkedPoissonSample.measurable_nearestMarkedPoint q)

set_option maxHeartbeats 2200000 in
theorem tendsto_periodicOrderedSpectralGeometryLaw
    (hProfile : BulkPeriodicOrderedSampledAnchorProfileLaw)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n)) (measurable_periodicOrderedSpectralGeometry (s n) (z n)))
      atTop (𝓝 (observationLaw MarkedPoissonSample.law measurable_poissonOrderedSpectralGeometry)) := by
  intro s
  let R (x : OrderedSampledAnchorProfiles) := orderedProfileSpectrum false x
  have hR : Continuous R := continuous_pi fun q ↦ continuous_orderedProfileSpectrum false q
  have h := (ProbabilityMeasure.continuous_map hR).continuousAt.tendsto.comp
    (hProfile δ hδ hδ' W L hW hL hN hScale z hz)
  change Tendsto (fun n ↦ (observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
    (measurable_orderedFullSampledAnchorProfiles (s n) (z n))).map R) atTop
    (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles).map R)) at h
  have hGoal : (observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles).map R =
      observationLaw MarkedPoissonSample.law measurable_poissonOrderedSpectralGeometry :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map hR.measurable measurable_poissonOrderedSampledAnchorProfiles)
  rw [hGoal] at h
  refine h.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  let μ := fullOrientedLineAnchorLaw (W n) (L n)
  let G := periodicOrderedSpectralGeometry (W := W n) (L := L n) (s n) (z n)
  have hG : Measurable G := measurable_periodicOrderedSpectralGeometry _ _
  change (μ.map (orderedFullSampledAnchorProfiles (s n) (z n))).map R = (matrixLaw (W n) (L n)).map G
  rw [Measure.map_map hR.measurable (measurable_orderedFullSampledAnchorProfiles (s n) (z n)),
    show R ∘ orderedFullSampledAnchorProfiles (s n) (z n) = G ∘ Prod.fst from rfl,
    ← Measure.map_map hG measurable_fst, show μ.map Prod.fst = _ from map_fst_fullOrientedLineAnchorLaw]

end NHBandPoisson
