module

public import NHBandPoisson.OrderedProfileWindowMembership
public import NHBandPoisson.BoundaryMembershipStability

/-! On the Borel count coupling, the spectral membership of each fixed
radial rank also agrees eventually in every prescribed window. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ENNReal Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

private theorem mem_iff_of_notMem_symmDiff {X : Type*} {x : X} {B C : Set X}
    (hx : x ∉ B ∆ C) : x ∈ B ↔ x ∈ C := by
  rw [mem_symmDiff] at hx
  tauto

set_option maxHeartbeats 2600000 in
theorem tendsto_periodicOrderedProfileWindowObservationLaw
    (hCoupling : BulkPeriodicSampledAnchorProfileBorelCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (left : Bool)
    {B : ℕ → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i)) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      ((measurable_orderedProfileWindowObservation left hB).comp (measurable_orderedFullSampledAnchorProfiles (s n) (z n))))
      atTop (𝓝 (observationLaw MarkedPoissonSample.law
        ((measurable_orderedProfileWindowObservation left hB).comp measurable_poissonOrderedSampledAnchorProfiles))) := by
  intro s
  choose C hC hFront hAvoid using fun i ↦ MarkedPoissonSample.exists_compact_spectralWindowApproximation (hB i) (hBb i)
  let U (i k : ℕ) := B i ∆ C i k
  have hU i k : MeasurableSet (U i k) := (hB i).symmDiff (hC i k).measurableSet
  have hUb i k : Bornology.IsBounded (U i k) := ((hBb i).union (hC i k).isBounded).subset symmDiff_subset_union
  let D (a : ℕ) := U a.unpair.1 a.unpair.2
  obtain ⟨P, hTarget, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz D
    (fun a ↦ hU a.unpair.1 a.unpair.2) (fun a ↦ hUb a.unpair.1 a.unpair.2)
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  have hτ : MeasurePreserving τ P MarkedPoissonSample.law := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) P (fullOrientedLineAnchorLaw (W n) (L n)) :=
    ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp
    (hTarget.symm ▸ inferInstance)
  have hFree := hτ.quasiMeasurePreserving.ae (ae_all_iff.mpr hAvoid)
  have hNoFront (i k : ℕ) := ae_poissonOrderedAnchorSpectrum_notMem_of_volume_eq_zero left
    (isClosed_frontier (s := C i k)).measurableSet
    ((hC i k).isBounded.closure.subset frontier_subset_closure) (hFront i k)
  have hNF := hτ.quasiMeasurePreserving.ae (ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hNoFront i))
  have hAtoms := hτ.quasiMeasurePreserving.ae (ae_of_ae_map MarkedPoissonSample.measurable_forgetLocations.aemeasurable
    (MarkedPoissonSample.map_law_forgetLocations.symm ▸ PlanarPoissonSample.ae_atoms_eq_sum_radialSpectralPoint))
  apply tendsto_observationLaw_of_measurePreserving_coupling P _ _ hπ hτ
    (fun n ↦ (measurable_orderedProfileWindowObservation left hB).comp (measurable_orderedFullSampledAnchorProfiles (s n) (z n)))
    ((measurable_orderedProfileWindowObservation left hB).comp measurable_poissonOrderedSampledAnchorProfiles)
  filter_upwards [hAS, hFree, hNF, hAtoms] with p hp hFreeP hNFP hAtomsP
  apply hp.1.fst_nhds.prodMk_nhds
  apply tendsto_pi_nhds.mpr
  intro q
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨k, hk⟩ := (hFreeP i).exists
  have hMatch := hp.2 (Nat.pair i k)
  simp only [D, Nat.unpair_pair] at hMatch
  let u n := orderedProfileSpectrum left (orderedFullSampledAnchorProfiles (s n) (z n) (π n p)) q
  let v := orderedProfileSpectrum left (poissonOrderedSampledAnchorProfiles (τ p)) q
  have hT : Tendsto u atTop (𝓝 v) :=
    (continuous_orderedProfileSpectrum left q).continuousAt.tendsto.comp hp.1.fst_nhds
  have hEv := eventually_mem_iff_of_tendsto_of_notMem_frontier hT (hNFP i k q)
  have hLim := mem_iff_of_notMem_symmDiff (poissonOrderedAnchorSpectrum_notMem_of_count_eq_zero
    (τ p) hAtomsP left (hU i k) (hUb i k) hk q)
  apply tendsto_const_nhds.congr'
  filter_upwards [hMatch, hEv] with n hn he
  have hFin := mem_iff_of_notMem_symmDiff (orderedFullSampledAnchorSpectrum_notMem_of_scaledCount_eq_zero
    left (s n) (z n) (π n p) (hn.trans hk) q)
  change decide (v ∈ B i) = decide (u n ∈ B i)
  rw [propext (hLim.trans (he.symm.trans hFin.symm))]

end NHBandPoisson
