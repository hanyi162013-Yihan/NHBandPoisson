module

public import NHBandPoisson.MarkedSpectralCouplingEventVariation
public import NHBandPoisson.ConditionedObservationEventVariation

/-! Fixed spectral counts in any bounded Borel window can be imposed
while observing both location-marked processes on the full plane. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal symmDiff

namespace NHBandPoisson

def periodicLocationPair {W L : ℕ} (s : ℝ) (z : ℂ) (a : BandMatrix W L) :
    MarkedVagueSpectrum×MarkedVagueSpectrum :=
  (wholePeriodicBarycenterObservation s z a,wholePeriodicMaximizerObservation s z a)

theorem measurable_periodicLocationPair {W L : ℕ} (s : ℝ) (z : ℂ) :
    Measurable (periodicLocationPair (W:=W) (L:=L) s z) :=
  (measurable_wholePeriodicBarycenterObservation s z).prodMk
    (measurable_wholePeriodicMaximizerObservation s z)

def markedPoissonLocationPair (x : MarkedPoissonSample.State) :
    MarkedVagueSpectrum×MarkedVagueSpectrum :=
  (MarkedPoissonSample.configuration x,MarkedPoissonSample.configuration x)

theorem measurable_markedPoissonLocationPair : Measurable markedPoissonLocationPair :=
  MarkedPoissonSample.continuous_configuration.measurable.prodMk
    MarkedPoissonSample.continuous_configuration.measurable

def BulkPeriodicWholeLocationConditionedLaw : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ (B : Set ℂ),MeasurableSet B → Bornology.IsBounded B → 0<volume.real B → ∀ m : ℕ,
        let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
        (∀ᶠ n in atTop,0<(matrixLaw (W n) (L n)).real (scaledSpectralCountEvent (s n) (z n) B m)) ∧
        Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
          (measurable_periodicLocationPair (s n) (z n)) (scaledSpectralCountEvent (s n) (z n) B m)) atTop
          (𝓝 (conditionedObservationLaw MarkedPoissonSample.law measurable_markedPoissonLocationPair
            (poissonSpectralCountEvent B m)))

set_option maxHeartbeats 1200000 in
theorem bulkPeriodicWholeLocationConditionedLaw_of_almostSure_and_mean
    (hCoupling : BulkPeriodicWholeLocationAlmostSure)
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit) :
    BulkPeriodicWholeLocationConditionedLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m s
  obtain ⟨P,hTarget,hMatrix,hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let π n (p : WholeLocationCouplingSpace W L) := p.2 n
  let μ n := matrixLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp
    (hTarget.symm ▸ inferInstanceAs (IsProbabilityMeasure MarkedPoissonSample.law))
  let E n := scaledSpectralCountEvent (W:=W n) (L:=L n) (s n) (z n) B m
  let D := poissonSpectralCountEvent B m
  have hE n : MeasurableSet (E n) := measurableSet_scaledSpectralCountEvent (s n) (z n) hB m
  have hD : MeasurableSet D := measurableSet_poissonSpectralCountEvent hB m
  let E' n := π n ⁻¹' E n
  let D' := τ ⁻¹' D
  have hE' n : MeasurableSet (E' n) := hπ n (hE n)
  have hD' : MeasurableSet D' := hτ hD
  have hMassE n : P.real (E' n)=(μ n).real (E n) := by
    change (P (π n ⁻¹' E n)).toReal=_
    rw [← Measure.map_apply (hπ n) (hE n),hMatrix n]
    rfl
  have hMassD : P.real D'=ν.real D := by
    change (P (τ ⁻¹' D)).toReal=_
    rw [← Measure.map_apply hτ hD,hTarget]
    rfl
  have hPos : 0<P.real D' := by
    rw [hMassD]
    change 0<MarkedPoissonSample.law.real {x | MarkedPoissonSample.spectralWindowCount B x=m}
    rw [MarkedPoissonSample.real_spectralWindowCountEvent hB hBb m]
    exact poissonMeasure_real_singleton_pos m (by exact hArea)
  have hDiff : Tendsto (fun n ↦ P.real (E' n∆D')) atTop (𝓝 0) :=
    tendsto_real_countEvent_symmDiff_in_markedCoupling hMean hδ hδ' W L hW hL hN hScale z hz
      P hTarget hMatrix hB hBb m (hAS.mono fun _ h ↦ h.1)
  refine ⟨?_,?_⟩
  · filter_upwards [hDiff.eventually (gt_mem_nhds hPos)] with n hn
    have hBound := (abs_measureReal_sub_le_measureReal_symmDiff (hE' n).nullMeasurableSet
      hD'.nullMeasurableSet).trans_lt hn
    rw [hMassE n] at hBound
    linarith only [(abs_lt.mp hBound).1]
  let A n := periodicLocationPair (W:=W n) (L:=L n) (s n) (z n)
  have hA n : Measurable (A n) := measurable_periodicLocationPair (s n) (z n)
  let Z := markedPoissonLocationPair
  have hZ : Measurable Z := measurable_markedPoissonLocationPair
  have hPairs : ∀ᵐ p ∂P,Tendsto (fun n ↦ A n (π n p)) atTop (𝓝 (Z (τ p))) :=
    hAS.mono fun _ h ↦ h.1.prodMk_nhds h.2
  have hCond := tendsto_conditionedObservationLaw_of_ae_tendsto_and_event_variation P
    (fun n ↦ (hA n).comp (hπ n)) (hZ.comp hτ) hE' hD' hPos hPairs hDiff
  have hSource n :
      conditionedObservationLaw P ((hA n).comp (hπ n)) (E' n)=
        conditionedObservationLaw (μ n) (hA n) (E n) :=
    conditionedObservationLaw_comp_of_measurePreserving ⟨hπ n,hMatrix n⟩ (hA n) (hE n)
  have hModel : conditionedObservationLaw P (hZ.comp hτ) D'=conditionedObservationLaw ν hZ D :=
    conditionedObservationLaw_comp_of_measurePreserving ⟨hτ,hTarget⟩ hZ hD
  change Tendsto (fun n ↦ conditionedObservationLaw P ((hA n).comp (hπ n)) (E' n)) atTop
    (𝓝 (conditionedObservationLaw P (hZ.comp hτ) D')) at hCond
  simpa only [hSource,hModel] using hCond

end NHBandPoisson
