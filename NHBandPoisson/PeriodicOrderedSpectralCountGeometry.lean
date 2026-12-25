module

public import NHBandPoisson.PeriodicOrderedSpectralGeometry
public import NHBandPoisson.OrderedProfileCountObservation

/-! The ordered spectrum and counts in prescribed bounded Borel windows,
read from the matrix alone, converge jointly. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev OrderedSpectralCountGeometry (m : ℕ) := (ℕ → ℂ) × (Fin m → ℕ)

def periodicOrderedSpectralCountGeometry {W L m : ℕ} [NeZero L] [NeZero (Fintype.card (Site W L))]
    (s : ℝ) (z : ℂ) (B : Fin m → Set ℂ) (A : BandMatrix W L) : OrderedSpectralCountGeometry m :=
  (periodicOrderedSpectralGeometry s z A, fun j ↦ scaledBandWindowCount s z (B j) A)

theorem measurable_periodicOrderedSpectralCountGeometry {W L m : ℕ} [NeZero L]
    [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ) {B : Fin m → Set ℂ} (hB : ∀ j, MeasurableSet (B j)) :
    Measurable (periodicOrderedSpectralCountGeometry (W := W) (L := L) s z B) :=
  (measurable_periodicOrderedSpectralGeometry s z).prodMk
    (Measurable.of_eval fun j ↦ measurable_scaledBandWindowCount s z (hB j))

theorem periodicOrderedSpectralCountGeometry_unitary {W L m : ℕ} [NeZero L]
    [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ) (B : Fin m → Set ℂ)
    (U : BlockUnitaryFamily W L) (A : BandMatrix W L) :
    periodicOrderedSpectralCountGeometry s z B (unitaryBlockConjugation U A) =
      periodicOrderedSpectralCountGeometry s z B A := by
  apply Prod.ext (periodicOrderedSpectralGeometry_unitary s z U A)
  funext j
  change scaledBandWindowCount s z (B j) (unitaryBlockConjugation U A) = scaledBandWindowCount s z (B j) A
  unfold scaledBandWindowCount
  rw [orderedEigenvalues_eq_of_charpoly_eq (charpoly_unitaryBlockConjugation U A)]

def poissonOrderedSpectralCountGeometry {m : ℕ} (B : Fin m → Set ℂ)
    (x : MarkedPoissonSample.State) : OrderedSpectralCountGeometry m :=
  (poissonOrderedSpectralGeometry x, fun j ↦ MarkedPoissonSample.spectralWindowCount (B j) x)

theorem measurable_poissonOrderedSpectralCountGeometry {m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ j, MeasurableSet (B j)) : Measurable (poissonOrderedSpectralCountGeometry B) :=
  measurable_poissonOrderedSpectralGeometry.prodMk
    (Measurable.of_eval fun j ↦ MarkedPoissonSample.measurable_spectralWindowCount (hB j))

set_option maxHeartbeats 2300000 in
theorem tendsto_periodicOrderedSpectralCountGeometryLaw
    (hCoupling : BulkPeriodicSampledAnchorProfileBorelCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {m : ℕ} {B : Fin m → Set ℂ} (hB : ∀ j, MeasurableSet (B j)) (hBb : ∀ j, Bornology.IsBounded (B j)) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ observationLaw (matrixLaw (W n) (L n))
      (measurable_periodicOrderedSpectralCountGeometry (s n) (z n) hB))
      atTop (𝓝 (observationLaw MarkedPoissonSample.law (measurable_poissonOrderedSpectralCountGeometry hB))) := by
  intro s
  let R (x : OrderedProfileCountObservation m) : OrderedSpectralCountGeometry m :=
    (orderedProfileSpectrum false x.1, x.2)
  have hR : Continuous R := ((continuous_pi fun q ↦ continuous_orderedProfileSpectrum false q).comp continuous_fst).prodMk continuous_snd
  have h := (ProbabilityMeasure.continuous_map hR).continuousAt.tendsto.comp
    (tendsto_periodicOrderedProfileCountObservationLaw hCoupling hδ hδ' W L hW hL hN hScale z hz hB hBb)
  change Tendsto (fun n ↦ (observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
    (measurable_periodicOrderedProfileCountObservation (s n) (z n) hB)).map R) atTop
    (𝓝 ((observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB)).map R)) at h
  have hGoal : (observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB)).map R =
      observationLaw MarkedPoissonSample.law (measurable_poissonOrderedSpectralCountGeometry hB) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map hR.measurable (measurable_poissonOrderedProfileCountObservation hB))
  rw [hGoal] at h
  refine h.congr fun n ↦ ?_
  apply ProbabilityMeasure.toMeasure_injective
  let μ := fullOrientedLineAnchorLaw (W n) (L n)
  let G := periodicOrderedSpectralCountGeometry (W := W n) (L := L n) (s n) (z n) B
  have hG : Measurable G := measurable_periodicOrderedSpectralCountGeometry _ _ hB
  change (μ.map (periodicOrderedProfileCountObservation (s n) (z n) B)).map R = (matrixLaw (W n) (L n)).map G
  rw [Measure.map_map hR.measurable (measurable_periodicOrderedProfileCountObservation (s n) (z n) hB),
    show R ∘ periodicOrderedProfileCountObservation (s n) (z n) B = G ∘ Prod.fst from rfl,
    ← Measure.map_map hG measurable_fst, show μ.map Prod.fst = _ from map_fst_fullOrientedLineAnchorLaw]

end NHBandPoisson
