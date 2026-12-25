module

public import NHBandPoisson.MarkedPoissonConditionedDecomposition
public import NHBandPoisson.ConditionalInputLaw

/-! The conditioned full-plane law also admits a full-sequence
almost-sure coupling of the conditioned matrices and Poisson sample. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace NHBandPoisson

def BulkPeriodicWholeLocationConditionedCoupling : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ W L : ℕ→ℕ,
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (z : ℕ→ℂ),(∀ n,z n∈bulk δ) →
      ∀ (B : Set ℂ),MeasurableSet B → Bornology.IsBounded B → 0<volume.real B → ∀ m : ℕ,
        let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
        ∃ P : Measure (WholeLocationCouplingSpace W L),
          P.map (fun p ↦ p.1.1)=cond MarkedPoissonSample.law (poissonSpectralCountEvent B m) ∧
            (∀ n,P.map (fun p ↦ p.2 n)=conditionalInputLaw (matrixLaw (W n) (L n))
              (scaledSpectralCountEvent (s n) (z n) B m)) ∧
            ∀ᵐ p ∂P,Tendsto (fun n ↦ periodicLocationPair (s n) (z n) (p.2 n))
              atTop (𝓝 (markedPoissonLocationPair p.1.1)) ∧
              MarkedPoissonSample.spectralWindowCount B p.1.1=m ∧
                ∀ᶠ n in atTop,scaledBandWindowCount (s n) (z n) B (p.2 n)=m

set_option maxHeartbeats 1300000 in
theorem bulkPeriodicWholeLocationConditionedCoupling_of_conditionedLaw
    (hLaw : BulkPeriodicWholeLocationConditionedLaw) : BulkPeriodicWholeLocationConditionedCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m s
  obtain ⟨hWindow,hWeak⟩ := hLaw δ hδ hδ' W L hW hL hN hScale z hz B hB hBb hArea m
  let E n := scaledSpectralCountEvent (W:=W n) (L:=L n) (s n) (z n) B m
  let D := poissonSpectralCountEvent B m
  let μ n := conditionalInputLaw (matrixLaw (W n) (L n)) (E n)
  let ν := cond MarkedPoissonSample.law D
  have hPos : 0<MarkedPoissonSample.law.real D := by
    change 0<MarkedPoissonSample.law.real {x | MarkedPoissonSample.spectralWindowCount B x=m}
    rw [MarkedPoissonSample.real_spectralWindowCountEvent hB hBb m]
    exact poissonMeasure_real_singleton_pos m (by exact hArea)
  have hNonzero : MarkedPoissonSample.law D≠0 := fun h ↦ hPos.ne' (by rw [measureReal_def,h,ENNReal.toReal_zero])
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hNonzero
  let A n := periodicLocationPair (W:=W n) (L:=L n) (s n) (z n)
  let Z := markedPoissonLocationPair
  have hA n : Measurable (A n) := measurable_periodicLocationPair (s n) (z n)
  have hZ : Measurable Z := measurable_markedPoissonLocationPair
  have hQ : observationLaw ν hZ=conditionedObservationLaw MarkedPoissonSample.law hZ D := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (conditionedObservationLaw_toMeasure_of_ne_zero MarkedPoissonSample.law hZ hNonzero).symm
  have hP n : observationLaw (μ n) (hA n)=conditionedObservationLaw
      (matrixLaw (W n) (L n)) (hA n) (E n) :=
    observationLaw_conditionalInputLaw_eq _ (hA n) _
  have hT : Tendsto (fun n ↦ observationLaw (μ n) (hA n)) atTop (𝓝 (observationLaw ν hZ)) := by
    simp_rw [hP,hQ]
    exact hWeak
  have : TopologicalSpace.PseudoMetrizableSpace MarkedVagueSpectrum := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace (MarkedVagueSpectrum×MarkedVagueSpectrum) :=
    TopologicalSpace.pseudoMetrizableSpace_prod
  have : SecondCountableTopology MarkedVagueSpectrum := inferInstance
  have : SecondCountableTopology (MarkedVagueSpectrum×MarkedVagueSpectrum) := inferInstance
  obtain ⟨P,hY,hN,hAS⟩ := exists_fullSequenceObservationCoupling_of_pseudometrizable μ ν A hA Z hZ hT
  have hD : MeasurableSet D := measurableSet_poissonSpectralCountEvent hB m
  have hTarget : ∀ᵐ p ∂P,p.1.1∈D :=
    ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable
      (hY.symm ▸ ae_mem_cond_of_measurableSet MarkedPoissonSample.law hD)
  have hAll : ∀ᵐ p ∂P,∀ n,(matrixLaw (W n) (L n)) (E n)≠0 → p.2 n∈E n := by
    rw [ae_all_iff]
    intro n
    by_cases h : (matrixLaw (W n) (L n)) (E n)=0
    · exact ae_of_all _ (fun _ hn ↦ (hn h).elim)
    · have hE : MeasurableSet (E n) := measurableSet_scaledSpectralCountEvent (s n) (z n) hB m
      have hSample := ae_mem_conditionalInputLaw_of_nonzero (matrixLaw (W n) (L n)) hE h
      exact (ae_of_ae_map ((measurable_pi_apply n).comp measurable_snd).aemeasurable
        ((hN n).symm ▸ hSample)).mono (fun _ hx _ ↦ hx)
  refine ⟨P,hY,hN,?_⟩
  filter_upwards [hAS,hTarget,hAll] with p hp hD' hAll'
  refine ⟨hp,hD',?_⟩
  filter_upwards [hWindow] with n hn
  exact hAll' n (fun h ↦ hn.ne' (by rw [measureReal_def,h,ENNReal.toReal_zero]))

end NHBandPoisson
