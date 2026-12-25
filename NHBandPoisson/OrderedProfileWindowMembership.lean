module

public import NHBandPoisson.OrderedProfileCountObservation
public import NHBandPoisson.PoissonSummableWindowApproximation
public import NHBandPoisson.PeriodicSampledAnchorRectangleCounts

/-! The radial readout retains membership in every chosen Borel window.
This enriches the geometry before adding marks to individual ranks. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev OrderedProfileWindowObservation := OrderedSampledAnchorProfiles × (ℕ → ℕ → Bool)

instance : BorelSpace OrderedProfileWindowObservation := by
  have : SecondCountableTopology OrderedSampledAnchorProfiles := inferInstance
  have : SecondCountableTopology (ℕ → ℕ → Bool) := inferInstance
  infer_instance

def orderedProfileSpectrum (left : Bool) (x : OrderedSampledAnchorProfiles) (q : ℕ) : ℂ :=
  (x q left).1.1

theorem continuous_orderedProfileSpectrum (left : Bool) (q : ℕ) :
    Continuous (fun x : OrderedSampledAnchorProfiles ↦ orderedProfileSpectrum left x q) :=
  continuous_fst.comp (continuous_fst.comp ((continuous_apply left).comp (continuous_apply q)))

def orderedProfileWindowObservation (left : Bool) (B : ℕ → Set ℂ)
    (x : OrderedSampledAnchorProfiles) : OrderedProfileWindowObservation :=
  (x, fun q i ↦ decide (orderedProfileSpectrum left x q ∈ B i))

theorem measurable_orderedProfileWindowObservation (left : Bool) {B : ℕ → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) : Measurable (orderedProfileWindowObservation left B) := by
  apply measurable_id.prodMk
  apply Measurable.of_eval
  intro q
  apply Measurable.of_eval
  intro i
  apply measurable_to_bool
  convert (continuous_orderedProfileSpectrum left q).measurable (hB i) using 1
  ext x
  simp

theorem orderedFullSampledAnchorSpectrum_notMem_of_scaledCount_eq_zero {W L : ℕ}
    [NeZero L] [NeZero (Fintype.card (Site W L))]
    (left : Bool) (s : ℝ) (z : ℂ) (x : FullAnchorInput W L) {B : Set ℂ}
    (h : scaledBandWindowCount s z B x.1 = 0) (q : ℕ) :
    orderedProfileSpectrum left (orderedFullSampledAnchorProfiles s z x) q ∉ B := by
  let r := rankIndexWithFallback (Fintype.card (Site W L)) q
  change (periodicNearestMarkedPoint false left s z x.1 r.val).1 ∉ B
  rw [periodicNearestMarkedPoint_eq_radialRankLineIndex, periodicLocationPoints_fst_eq_barycenter]
  exact periodicBarycenterAtoms_avoid s z x.1 h (left, periodicRadialRankLineIndex left s z r x.1)

theorem poissonOrderedAnchorSpectrum_notMem_of_atoms_eq_zero (x : MarkedPoissonSample.State)
    (hAtoms : PlanarPoissonSample.atoms (MarkedPoissonSample.forgetLocations x) =
      Measure.sum (fun q : ℕ ↦ Measure.dirac (PlanarPoissonSample.radialSpectralPoint (MarkedPoissonSample.forgetLocations x) q)))
    (left : Bool) {B : Set ℂ} (hB : MeasurableSet B)
    (hZero : PlanarPoissonSample.atoms (MarkedPoissonSample.forgetLocations x) B = 0) (q : ℕ) :
    orderedProfileSpectrum left (poissonOrderedSampledAnchorProfiles x) q ∉ B := by
  intro hm
  rw [hAtoms, Measure.sum_apply _ hB] at hZero
  have hLe : (Measure.dirac (orderedProfileSpectrum left (poissonOrderedSampledAnchorProfiles x) q)) B ≤
      PlanarPoissonSample.atoms (MarkedPoissonSample.forgetLocations x) B := by
    rw [hAtoms, Measure.sum_apply _ hB]
    exact ENNReal.le_tsum (f := fun j ↦
      (Measure.dirac (PlanarPoissonSample.radialSpectralPoint (MarkedPoissonSample.forgetLocations x) j)) B) q
  rw [Measure.dirac_apply_of_mem hm, hAtoms, Measure.sum_apply _ hB, hZero] at hLe
  exact one_ne_zero (nonpos_iff_eq_zero.mp hLe)

theorem poissonOrderedAnchorSpectrum_notMem_of_count_eq_zero (x : MarkedPoissonSample.State)
    (hAtoms : PlanarPoissonSample.atoms (MarkedPoissonSample.forgetLocations x) =
      Measure.sum (fun q : ℕ ↦ Measure.dirac (PlanarPoissonSample.radialSpectralPoint (MarkedPoissonSample.forgetLocations x) q)))
    (left : Bool) {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B)
    (hZero : MarkedPoissonSample.spectralWindowCount B x = 0) (q : ℕ) :
    orderedProfileSpectrum left (poissonOrderedSampledAnchorProfiles x) q ∉ B := by
  apply poissonOrderedAnchorSpectrum_notMem_of_atoms_eq_zero x hAtoms left hB ?_ q
  obtain ⟨j, hj⟩ := PlanarPoissonSample.exists_nat_atoms_apply_of_bounded (MarkedPoissonSample.forgetLocations x) hB hBb
  have hJ : MarkedPoissonSample.spectralWindowCount B x = j := by simp [MarkedPoissonSample.spectralWindowCount, hj]
  rw [hZero] at hJ
  rw [hj, ← hJ, Nat.cast_zero]

theorem ae_poissonOrderedAnchorSpectrum_notMem_of_volume_eq_zero (left : Bool)
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) (hVol : volume B = 0) :
    ∀ᵐ x ∂MarkedPoissonSample.law, ∀ q,
      orderedProfileSpectrum left (poissonOrderedSampledAnchorProfiles x) q ∉ B := by
  have hZ : ∀ᵐ x ∂PlanarPoissonSample.law, PlanarPoissonSample.atoms x B = 0 := by
    rw [ae_iff]
    exact nonpos_iff_eq_zero.mp ((PlanarPoissonSample.measure_atoms_ne_zero_le_area hB hBb).trans (le_of_eq hVol))
  have hMap := MarkedPoissonSample.map_law_forgetLocations
  have hP := ae_of_ae_map MarkedPoissonSample.measurable_forgetLocations.aemeasurable (hMap.symm ▸ hZ)
  have hA := ae_of_ae_map MarkedPoissonSample.measurable_forgetLocations.aemeasurable
    (hMap.symm ▸ PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint)
  filter_upwards [hP, hA] with x hz hx q
  exact poissonOrderedAnchorSpectrum_notMem_of_atoms_eq_zero x hx left hB hz q

end NHBandPoisson
