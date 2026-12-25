module

public import NHBandPoisson.PeriodicNearestBlockProfileLaw
public import NHBandPoisson.ObservationCouplingWithLabels

/-! The coupling of radially ordered full profiles preserves exact
eventual counts in each prescribed bounded Borel window. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def BulkPeriodicNearestBlockProfileBorelCoupling : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ B : ℕ→Set ℂ,(∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
        let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
        ∃ P : Measure (WholeLocationCouplingSpace W L),
          P.map (fun p ↦ p.1.1)=MarkedPoissonSample.law ∧
            (∀ n,P.map (fun p ↦ p.2 n)=matrixLaw (W n) (L n)) ∧
            ∀ᵐ p ∂P,Tendsto (fun n ↦ periodicNearestBlockProfileObservation (s n) (z n) (p.2 n))
              atTop (𝓝 (poissonNearestBlockProfileObservation p.1.1)) ∧
              ∀ i,∀ᶠ n in atTop,scaledBandWindowCount (s n) (z n) (B i) (p.2 n)=
                MarkedPoissonSample.spectralWindowCount (B i) p.1.1

set_option maxHeartbeats 1300000 in
theorem bulkPeriodicNearestBlockProfileBorelCoupling_of_coupling_and_mean
    (hCoupling : BulkPeriodicNearestBlockProfileCoupling)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicNearestBlockProfileBorelCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb s
  obtain ⟨P₀,hTarget,hMatrix,hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let π n (p : WholeLocationCouplingSpace W L) := p.2 n
  let μ n := matrixLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have : IsProbabilityMeasure P₀ := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp
    (hTarget.symm ▸ inferInstanceAs (IsProbabilityMeasure MarkedPoissonSample.law))
  let A n := periodicNearestBlockProfileObservation (W:=W n) (L:=L n) (s n) (z n)
  let Z := poissonNearestBlockProfileObservation
  let U n i := scaledBandWindowCount (W:=W n) (L:=L n) (s n) (z n) (B i)
  let V i := MarkedPoissonSample.spectralWindowCount (B i)
  have hA n : Measurable (A n) := measurable_periodicNearestBlockProfileObservation (s n) (z n)
  have hZ : Measurable Z := measurable_poissonNearestBlockProfileObservation
  have hU n i : Measurable (U n i) := measurable_scaledBandWindowCount (s n) (z n) (hB i)
  have hV i : Measurable (V i) := MarkedPoissonSample.measurable_spectralWindowCount (hB i)
  have hMatch i : Tendsto (fun n ↦ P₀.real {p | U n i (p.2 n)≠V i p.1.1}) atTop (𝓝 0) := by
    apply tendsto_real_discreteMismatch_of_event_variation P₀
      (fun n ↦ (hU n i).comp (hπ n)) ((hV i).comp hτ)
    intro m
    exact tendsto_real_countEvent_symmDiff_in_markedCoupling hMean hδ hδ' W L hW hL hN hScale z hz
      P₀ hTarget hMatrix (hB i) (hBb i) m (hAS.mono fun _ h ↦ h.snd_nhds.snd_nhds.fst_nhds)
  exact exists_fullSequenceObservationCoupling_with_countableLabels_of_pseudometrizable
    μ ν A hA Z hZ U hU V hV P₀ hTarget hMatrix hAS hMatch

end NHBandPoisson
