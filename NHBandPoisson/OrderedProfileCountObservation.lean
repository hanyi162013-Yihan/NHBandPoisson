module

public import NHBandPoisson.PeriodicSampledAnchorBorelCoupling
public import NHBandPoisson.PeriodicFullAnchorCountDirectionLaw
public import NHBandPoisson.ObservationLawFromCoupling

/-! Ordered profile geometry and the count vector in finitely many
bounded Borel windows converge jointly. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

abbrev OrderedProfileCountObservation (m : ℕ) := OrderedSampledAnchorProfiles × (Fin m → ℕ)

instance (m : ℕ) : BorelSpace (OrderedProfileCountObservation m) := by
  have : SecondCountableTopology OrderedSampledAnchorProfiles := inferInstance
  have : SecondCountableTopology (Fin m → ℕ) := inferInstance
  infer_instance

def periodicOrderedProfileCountObservation {W L m : ℕ} [NeZero L] [NeZero (Fintype.card (Site W L))]
    (s : ℝ) (z : ℂ) (B : Fin m → Set ℂ) (x : FullAnchorInput W L) : OrderedProfileCountObservation m :=
  ((periodicSampledAnchorProfileCountObservation s z B x).1.1, (periodicSampledAnchorProfileCountObservation s z B x).2)

theorem measurable_periodicOrderedProfileCountObservation {W L m : ℕ} [NeZero L]
    [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ) {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (periodicOrderedProfileCountObservation (W := W) (L := L) s z B) := by
  have h := measurable_periodicSampledAnchorProfileCountObservation (W := W) (L := L) s z hB
  exact h.fst.fst.prodMk h.snd

theorem periodicOrderedProfileCountObservation_unitary {W L m : ℕ} [NeZero L]
    [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ) (B : Fin m → Set ℂ)
    (U : BlockUnitaryFamily W L) (x : FullAnchorInput W L) :
    periodicOrderedProfileCountObservation s z B (unitaryFamilyAnchorInput U x) =
      periodicOrderedProfileCountObservation s z B x :=
  congrArg (fun p : SampledAnchorProfileCountObservation m ↦ (p.1.1, p.2))
    (periodicSampledAnchorProfileCountObservation_unitary s z B U x)

def poissonOrderedProfileCountObservation {m : ℕ} (B : Fin m → Set ℂ) (x : MarkedPoissonSample.State) :
    OrderedProfileCountObservation m :=
  (poissonOrderedSampledAnchorProfiles x, fun i ↦ MarkedPoissonSample.spectralWindowCount (B i) x)

theorem measurable_poissonOrderedProfileCountObservation {m : ℕ} {B : Fin m → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) : Measurable (poissonOrderedProfileCountObservation B) :=
  measurable_poissonOrderedSampledAnchorProfiles.prodMk
    (Measurable.of_eval fun i ↦ MarkedPoissonSample.measurable_spectralWindowCount (hB i))

set_option maxHeartbeats 1300000 in
theorem tendsto_periodicOrderedProfileCountObservationLaw
    (hCoupling : BulkPeriodicSampledAnchorProfileBorelCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {m : ℕ} {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i)) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (measurable_periodicOrderedProfileCountObservation (s n) (z n) hB))
      atTop (𝓝 (observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB))) := by
  intro s
  let B' (j : ℕ) := if h : j < m then B ⟨j, h⟩ else ∅
  have hB' j : MeasurableSet (B' j) := by dsimp [B']; split <;> first | exact hB _ | exact MeasurableSet.empty
  have hBb' j : Bornology.IsBounded (B' j) := by
    dsimp [B']; split <;> first | exact hBb _ | exact Bornology.isBounded_empty
  obtain ⟨P, hTarget, hFull, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz B' hB' hBb'
  let τ (x : FullAnchorCouplingSpace W L) := x.1.1
  let π n (x : FullAnchorCouplingSpace W L) := x.2 n
  have hτ : MeasurePreserving τ P MarkedPoissonSample.law := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) P (fullOrientedLineAnchorLaw (W n) (L n)) :=
    ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  apply tendsto_observationLaw_of_measurePreserving_coupling P _ _ hπ hτ
    (fun n ↦ measurable_periodicOrderedProfileCountObservation (s n) (z n) hB)
    (measurable_poissonOrderedProfileCountObservation hB)
  filter_upwards [hAS] with p hp
  apply hp.1.fst_nhds.prodMk_nhds
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [hp.2 i.val] with n hn
  change MarkedPoissonSample.spectralWindowCount (B i) p.1.1 =
    scaledBandWindowCount (s n) (z n) (B i) (p.2 n).1
  simpa only [B', dite_eq_left i.isLt, Fin.eta, s] using hn.symm

end NHBandPoisson
