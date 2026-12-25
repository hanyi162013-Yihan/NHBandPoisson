module

public import NHBandPoisson.PeriodicNearestBlockProfileBorelCoupling
public import NHBandPoisson.ConditionalInputLaw

/-! Joint ordered and vague profile limits under conditions on any
finite vector of bounded Borel window counts. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def scaledSpectralCountVectorEvent {W L q : ℕ} (s : ℝ) (z : ℂ) (B : Fin q → Set ℂ)
    (C : Set (Fin q → ℕ)) : Set (BandMatrix W L) :=
  {A | (fun i ↦ scaledBandWindowCount s z (B i) A) ∈ C}

theorem measurableSet_scaledSpectralCountVectorEvent {W L q : ℕ} (s : ℝ) (z : ℂ)
    {B : Fin q → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (C : Set (Fin q → ℕ)) :
    MeasurableSet (scaledSpectralCountVectorEvent (W := W) (L := L) s z B C) :=
  measurable_scaledBandWindowCountVector s z hB C.to_countable.measurableSet

def poissonSpectralCountVectorEvent {q : ℕ} (B : Fin q → Set ℂ)
    (C : Set (Fin q → ℕ)) : Set MarkedPoissonSample.State :=
  {x | (fun i ↦ MarkedPoissonSample.spectralWindowCount (B i) x) ∈ C}

theorem measurableSet_poissonSpectralCountVectorEvent {q : ℕ} {B : Fin q → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (C : Set (Fin q → ℕ)) :
    MeasurableSet (poissonSpectralCountVectorEvent B C) :=
  (Measurable.of_eval fun i ↦ MarkedPoissonSample.measurable_spectralWindowCount (hB i))
    C.to_countable.measurableSet

abbrev NearestProfileCountObservation (q : ℕ) := NearestBlockProfileObservation × (Fin q → ℕ)

instance (q : ℕ) : BorelSpace (NearestProfileCountObservation q) := by
  have : SecondCountableTopology NearestBlockProfileObservation := inferInstance
  have : SecondCountableTopology (Fin q → ℕ) := inferInstance
  infer_instance

def periodicNearestProfileCountObservation {W L q : ℕ} (s : ℝ) (z : ℂ) (B : Fin q → Set ℂ)
    (A : BandMatrix W L) : NearestProfileCountObservation q :=
  (periodicNearestBlockProfileObservation s z A, fun i ↦ scaledBandWindowCount s z (B i) A)

theorem measurable_periodicNearestProfileCountObservation {W L q : ℕ} (s : ℝ) (z : ℂ)
    {B : Fin q → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (periodicNearestProfileCountObservation (W := W) (L := L) s z B) :=
  (measurable_periodicNearestBlockProfileObservation s z).prodMk (measurable_scaledBandWindowCountVector s z hB)

def poissonNearestProfileCountObservation {q : ℕ} (B : Fin q → Set ℂ)
    (x : MarkedPoissonSample.State) : NearestProfileCountObservation q :=
  (poissonNearestBlockProfileObservation x, fun i ↦ MarkedPoissonSample.spectralWindowCount (B i) x)

theorem measurable_poissonNearestProfileCountObservation {q : ℕ} {B : Fin q → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) : Measurable (poissonNearestProfileCountObservation B) :=
  measurable_poissonNearestBlockProfileObservation.prodMk
    (Measurable.of_eval fun i ↦ MarkedPoissonSample.measurable_spectralWindowCount (hB i))

def BulkPeriodicNearestProfileCountConditionedLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (q : ℕ) (B : Fin q → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
        ∀ C : Set (Fin q → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (scaledSpectralCountVectorEvent (s n) (z n) B C)) ∧
          Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n))
            (measurable_periodicNearestProfileCountObservation (s n) (z n) hB)
            (scaledSpectralCountVectorEvent (s n) (z n) B C)) atTop
            (𝓝 (conditionedObservationLaw MarkedPoissonSample.law (measurable_poissonNearestProfileCountObservation hB)
              (poissonSpectralCountVectorEvent B C)))

theorem bulkPeriodicNearestProfileCountConditionedLaw_of_borelCoupling
    (hCoupling : BulkPeriodicNearestBlockProfileBorelCoupling) : BulkPeriodicNearestProfileCountConditionedLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q B hB hBb C hPosD s
  let B' (i : ℕ) := if h : i < q then B ⟨i, h⟩ else ∅
  have hB' (i : ℕ) : MeasurableSet (B' i) := by
    dsimp [B']
    split
    · exact hB _
    · exact MeasurableSet.empty
  have hBb' (i : ℕ) : Bornology.IsBounded (B' i) := by
    dsimp [B']
    split
    · exact hBb _
    · exact Bornology.isBounded_empty
  obtain ⟨P, hTarget, hMatrix, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale z hz B' hB' hBb'
  let τ (p : WholeLocationCouplingSpace W L) := p.1.1
  let π n (p : WholeLocationCouplingSpace W L) := p.2 n
  let μ n := matrixLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp
    (hTarget.symm ▸ inferInstanceAs (IsProbabilityMeasure MarkedPoissonSample.law))
  let E n := scaledSpectralCountVectorEvent (W := W n) (L := L n) (s n) (z n) B C
  let D := poissonSpectralCountVectorEvent B C
  have hE n : MeasurableSet (E n) := measurableSet_scaledSpectralCountVectorEvent (s n) (z n) hB C
  have hD : MeasurableSet D := measurableSet_poissonSpectralCountVectorEvent hB C
  let E' n := π n ⁻¹' E n
  let D' := τ ⁻¹' D
  have hE' n : MeasurableSet (E' n) := hπ n (hE n)
  have hD' : MeasurableSet D' := hτ hD
  have hMassE n : P.real (E' n) = (μ n).real (E n) := by
    change (P (π n ⁻¹' E n)).toReal = _
    rw [← Measure.map_apply (hπ n) (hE n), hMatrix n]
    rfl
  have hPos : 0 < P.real D' := by
    change 0 < (P (τ ⁻¹' D)).toReal
    rw [← Measure.map_apply hτ hD, hTarget]
    exact hPosD
  have hCountsAS : ∀ᵐ p ∂P, ∀ᶠ n in atTop, ∀ i : Fin q,
      scaledBandWindowCount (s n) (z n) (B i) (p.2 n) =
        MarkedPoissonSample.spectralWindowCount (B i) p.1.1 := by
    filter_upwards [hAS] with p hp
    apply eventually_all.mpr
    intro i
    simpa only [B', dite_eq_left i.isLt, Fin.eta] using hp.2 i.val
  have hDiff : Tendsto (fun n ↦ P.real (E' n ∆ D')) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem P (fun n ↦ (hE' n).symmDiff hD')
    filter_upwards [hCountsAS] with p hp
    filter_upwards [hp] with n hn
    have he : p ∈ E' n ↔ p ∈ D' := by
      change (fun i ↦ scaledBandWindowCount (s n) (z n) (B i) (p.2 n)) ∈ C ↔
        (fun i ↦ MarkedPoissonSample.spectralWindowCount (B i) p.1.1) ∈ C
      rw [funext hn]
    simp [Set.mem_symmDiff, he]
  refine ⟨?_, ?_⟩
  · filter_upwards [hDiff.eventually (gt_mem_nhds hPos)] with n hn
    have hBound := (abs_measureReal_sub_le_measureReal_symmDiff (hE' n).nullMeasurableSet
      hD'.nullMeasurableSet).trans_lt hn
    rw [hMassE n] at hBound
    linarith only [(abs_lt.mp hBound).1]
  let A n := periodicNearestProfileCountObservation (W := W n) (L := L n) (s n) (z n) B
  have hA n : Measurable (A n) := measurable_periodicNearestProfileCountObservation (s n) (z n) hB
  let Z := poissonNearestProfileCountObservation B
  have hZ : Measurable Z := measurable_poissonNearestProfileCountObservation hB
  have hJoint : ∀ᵐ p ∂P, Tendsto (fun n ↦ A n (π n p)) atTop (𝓝 (Z (τ p))) := by
    filter_upwards [hAS, hCountsAS] with p hp hCounts
    have he : (fun n i ↦ scaledBandWindowCount (s n) (z n) (B i) (p.2 n)) =ᶠ[atTop]
        (fun _ i ↦ MarkedPoissonSample.spectralWindowCount (B i) p.1.1) :=
      hCounts.mono (fun _ hn ↦ funext hn)
    exact hp.1.prodMk_nhds (tendsto_const_nhds.congr' he.symm)
  have hCond := tendsto_conditionedObservationLaw_of_ae_tendsto_and_event_variation P
    (fun n ↦ (hA n).comp (hπ n)) (hZ.comp hτ) hE' hD' hPos hJoint hDiff
  have hSource n :
      conditionedObservationLaw P ((hA n).comp (hπ n)) (E' n) =
        conditionedObservationLaw (μ n) (hA n) (E n) :=
    conditionedObservationLaw_comp_of_measurePreserving ⟨hπ n, hMatrix n⟩ (hA n) (hE n)
  have hModel : conditionedObservationLaw P (hZ.comp hτ) D' = conditionedObservationLaw ν hZ D :=
    conditionedObservationLaw_comp_of_measurePreserving ⟨hτ, hTarget⟩ hZ hD
  simpa only [hSource, hModel] using hCond

def BulkPeriodicNearestProfileCountConditionedCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 4 ≤ L n) → Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (q : ℕ) (B : Fin q → Set ℂ), (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
        ∀ C : Set (Fin q → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          ∃ P : Measure (WholeLocationCouplingSpace W L),
            P.map (fun p ↦ p.1.1) = cond MarkedPoissonSample.law (poissonSpectralCountVectorEvent B C) ∧
              (∀ n, P.map (fun p ↦ p.2 n) = conditionalInputLaw (matrixLaw (W n) (L n))
                (scaledSpectralCountVectorEvent (s n) (z n) B C)) ∧
              ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicNearestBlockProfileObservation (s n) (z n) (p.2 n))
                atTop (𝓝 (poissonNearestBlockProfileObservation p.1.1)) ∧
                p.1.1 ∈ poissonSpectralCountVectorEvent B C ∧
                ∀ᶠ n in atTop, ∀ i, scaledBandWindowCount (s n) (z n) (B i) (p.2 n) =
                  MarkedPoissonSample.spectralWindowCount (B i) p.1.1

theorem bulkPeriodicNearestProfileCountConditionedCoupling_of_law
    (hLaw : BulkPeriodicNearestProfileCountConditionedLaw) : BulkPeriodicNearestProfileCountConditionedCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q B hB hBb C hPos s
  obtain ⟨_, hWeak⟩ := hLaw δ hδ hδ' W L hW hL hN hScale z hz q B hB hBb C hPos
  let E n := scaledSpectralCountVectorEvent (W := W n) (L := L n) (s n) (z n) B C
  let D := poissonSpectralCountVectorEvent B C
  let μ n := conditionalInputLaw (matrixLaw (W n) (L n)) (E n)
  let ν := cond MarkedPoissonSample.law D
  have hNonzero : MarkedPoissonSample.law D ≠ 0 :=
    fun h ↦ hPos.ne' (by rw [measureReal_def, h, ENNReal.toReal_zero])
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hNonzero
  let A n := periodicNearestProfileCountObservation (W := W n) (L := L n) (s n) (z n) B
  let Z := poissonNearestProfileCountObservation B
  have hA n : Measurable (A n) := measurable_periodicNearestProfileCountObservation (s n) (z n) hB
  have hZ : Measurable Z := measurable_poissonNearestProfileCountObservation hB
  have hQ : observationLaw ν hZ = conditionedObservationLaw MarkedPoissonSample.law hZ D := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (conditionedObservationLaw_toMeasure_of_ne_zero MarkedPoissonSample.law hZ hNonzero).symm
  have hP n : observationLaw (μ n) (hA n) = conditionedObservationLaw
      (matrixLaw (W n) (L n)) (hA n) (E n) :=
    observationLaw_conditionalInputLaw_eq _ (hA n) _
  have hT : Tendsto (fun n ↦ observationLaw (μ n) (hA n)) atTop (𝓝 (observationLaw ν hZ)) := by
    simp_rw [hP, hQ]
    exact hWeak
  obtain ⟨P, hY, hN, hAS⟩ := exists_fullSequenceObservationCoupling_of_pseudometrizable μ ν A hA Z hZ hT
  have hD : MeasurableSet D := measurableSet_poissonSpectralCountVectorEvent hB C
  have hTarget : ∀ᵐ p ∂P, p.1.1 ∈ D :=
    ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable
      (hY.symm ▸ ae_mem_cond_of_measurableSet MarkedPoissonSample.law hD)
  refine ⟨P, hY, hN, ?_⟩
  filter_upwards [hAS, hTarget] with p hp hpD
  refine ⟨hp.fst_nhds, hpD, ?_⟩
  have hCounts := hp.snd_nhds
  rw [nhds_discrete (Fin q → ℕ)] at hCounts
  exact (tendsto_pure.mp hCounts).mono fun _ hn i ↦ congrFun hn i

end NHBandPoisson
