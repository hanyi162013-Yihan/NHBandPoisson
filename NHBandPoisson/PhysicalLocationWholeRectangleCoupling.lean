module

public import NHBandPoisson.MarkedRectangleCouplingVariation

/-! One full-sequence coupling gives eventual exact agreement of
both oriented location measurements in prescribed marked rectangles. -/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace NHBandPoisson

def BulkPeriodicWholeLocationBoundedRectangleCoupling : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ (b : ℕ→Bool) (B : ℕ→Set ℂ) (T : ℕ→Set ℝ),
        (∀ i,MeasurableSet (B i)) → (∀ i,Bornology.IsBounded (B i)) →
        (∀ i,MeasurableSet (T i)) → (∀ i,Bornology.IsBounded (T i)) →
        (∀ i,uniformBlockLocationLaw (frontier (T i))=0) →
          let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
          let D i := orientedSpectralWindow (b i) (B i) (T i)
          ∃ P : Measure (WholeLocationCouplingSpace W L),
            P.map (fun p ↦ p.1.1)=MarkedPoissonSample.law ∧
              (∀ n,P.map (fun p ↦ p.2 n)=matrixLaw (W n) (L n)) ∧
              ∀ᵐ p ∂P,Tendsto (fun n ↦ periodicLocationPair (s n) (z n) (p.2 n))
                atTop (𝓝 (markedPoissonLocationPair p.1.1)) ∧
                ∀ i,∀ᶠ n in atTop,∀ maximizer,
                  markedVagueCount (D i) (periodicLocationObservation maximizer (s n) (z n) (p.2 n))=
                    markedVagueCount (D i) (MarkedPoissonSample.configuration p.1.1)

set_option maxHeartbeats 1300000 in
theorem bulkPeriodicWholeLocationBoundedRectangleCoupling_of_almostSure_and_mean
    (hCoupling : BulkPeriodicWholeLocationAlmostSure)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicWholeLocationBoundedRectangleCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz b B T hB hBb hT hTb hBoundary s D
  obtain ⟨P₀,hTarget,hMatrix,hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let π n (p : WholeLocationCouplingSpace W L) := p.2 n
  let μ n := matrixLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have : IsProbabilityMeasure P₀ := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp
    (hTarget.symm ▸ inferInstanceAs (IsProbabilityMeasure MarkedPoissonSample.law))
  let A n := periodicLocationPair (W:=W n) (L:=L n) (s n) (z n)
  let Z := markedPoissonLocationPair
  let U n i (a : BandMatrix (W n) (L n)) (maximizer : Bool) :=
    markedVagueCount (D i) (periodicLocationObservation maximizer (s n) (z n) a)
  let V i (x : MarkedPoissonSample.State) (_ : Bool) :=
    markedVagueCount (D i) (MarkedPoissonSample.configuration x)
  have hA n : Measurable (A n) := measurable_periodicLocationPair (s n) (z n)
  have hZ : Measurable Z := measurable_markedPoissonLocationPair
  have hD i : MeasurableSet (D i) := measurableSet_orientedSpectralWindow (b i) (hB i) (hT i)
  have hU n i : Measurable (U n i) :=
    Measurable.of_eval fun m ↦ (measurable_markedVagueCount (hD i)).comp
      (measurable_periodicLocationObservation m (s n) (z n))
  have hV i : Measurable (V i) :=
    Measurable.of_eval fun _ ↦ (measurable_markedVagueCount (hD i)).comp
      MarkedPoissonSample.continuous_configuration.measurable
  have hPairs : ∀ᵐ p ∂P₀,Tendsto (fun n ↦ A n (π n p)) atTop (𝓝 (Z (τ p))) :=
    hAS.mono fun _ h ↦ h.1.prodMk_nhds h.2
  have hIndividual i (maximizer : Bool) :
      Tendsto (fun n ↦ P₀.real {p | U n i (p.2 n) maximizer≠V i p.1.1 maximizer}) atTop (𝓝 0) := by
    apply tendsto_real_markedRectangleMismatch_in_markedCoupling hMean hδ hδ' W L hW hL hN hScale z hz
      P₀ hTarget hMatrix maximizer (b i) (hB i) (hBb i) (hT i) (hTb i) (hBoundary i)
    cases maximizer
    · exact hAS.mono fun _ h ↦ h.1
    · exact hAS.mono fun _ h ↦ h.2
  have hMatch i : Tendsto (fun n ↦ P₀.real {p | U n i (p.2 n)≠V i p.1.1}) atTop (𝓝 0) := by
    let E n (m : Bool) := {p : WholeLocationCouplingSpace W L | U n i (p.2 n) m≠V i p.1.1 m}
    have hSub n : {p | U n i (p.2 n)≠V i p.1.1}⊆⋃ m,E n m := by
      intro p hp
      by_contra! h
      apply hp
      funext m
      apply not_not.mp
      exact fun hm ↦ h (mem_iUnion.mpr ⟨m,hm⟩)
    have hUpper : Tendsto (fun n ↦ ∑ m : Bool,P₀.real (E n m)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun (m : Bool) _ ↦ hIndividual i m)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun _ ↦ measureReal_nonneg) (fun n ↦ (measureReal_mono (μ:=P₀) (hSub n)).trans
        (measureReal_iUnion_fintype_le (E n)))
  have : TopologicalSpace.PseudoMetrizableSpace MarkedVagueSpectrum := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (MarkedVagueSpectrum×MarkedVagueSpectrum) :=
    TopologicalSpace.pseudoMetrizableSpace_prod
  have : SecondCountableTopology MarkedVagueSpectrum := inferInstance
  have : SecondCountableTopology (MarkedVagueSpectrum×MarkedVagueSpectrum) := inferInstance
  obtain ⟨P,hY,hN,hAgree⟩ := exists_fullSequenceObservationCoupling_with_countableLabels_of_pseudometrizable
    μ ν A hA Z hZ U hU V hV P₀ hTarget hMatrix hPairs hMatch
  refine ⟨P,hY,hN,?_⟩
  filter_upwards [hAgree] with p hp
  refine ⟨hp.1,fun i ↦ ?_⟩
  filter_upwards [hp.2 i] with n hn
  exact fun m ↦ congrFun hn m

end NHBandPoisson
