module

public import NHBandPoisson.PeriodicSampledAnchorBorelCoupling
public import NHBandPoisson.PeriodicNearestProfileCountConditioning

/-! The joint sampled-anchor profile limit persists under any
positive-probability condition on a finite Borel count vector. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def sampledAnchorProfileCountVectorEvent {W L q : ℕ} (s : ℝ) (z : ℂ) (B : Fin q → Set ℂ)
    (C : Set (Fin q → ℕ)) : Set (FullAnchorInput W L) :=
  Prod.fst ⁻¹' scaledSpectralCountVectorEvent s z B C

theorem measurableSet_sampledAnchorProfileCountVectorEvent {W L q : ℕ} (s : ℝ) (z : ℂ)
    {B : Fin q → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (C : Set (Fin q → ℕ)) :
    MeasurableSet (sampledAnchorProfileCountVectorEvent (W := W) (L := L) s z B C) :=
  measurable_fst (measurableSet_scaledSpectralCountVectorEvent s z hB C)

abbrev SampledAnchorProfileCountObservation (q : ℕ) := SampledAnchorProfileJointObservation × (Fin q → ℕ)

instance (q : ℕ) : BorelSpace (SampledAnchorProfileCountObservation q) := by
  have : SecondCountableTopology SampledAnchorProfileJointObservation := inferInstance
  have : SecondCountableTopology (Fin q → ℕ) := inferInstance
  infer_instance

def periodicSampledAnchorProfileCountObservation {W L q : ℕ} [NeZero L] [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ) (B : Fin q → Set ℂ)
    (A : FullAnchorInput W L) : SampledAnchorProfileCountObservation q :=
  (periodicSampledAnchorProfileJointObservation s z A, fun i ↦ scaledBandWindowCount s z (B i) A.1)

theorem measurable_periodicSampledAnchorProfileCountObservation {W L q : ℕ} [NeZero L] [NeZero (Fintype.card (Site W L))] (s : ℝ) (z : ℂ)
    {B : Fin q → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) :
    Measurable (periodicSampledAnchorProfileCountObservation (W := W) (L := L) s z B) :=
  (measurable_periodicSampledAnchorProfileJointObservation s z).prodMk ((measurable_scaledBandWindowCountVector s z hB).comp measurable_fst)

def poissonSampledAnchorProfileCountObservation {q : ℕ} (B : Fin q → Set ℂ)
    (x : MarkedPoissonSample.State) : SampledAnchorProfileCountObservation q :=
  (poissonSampledAnchorProfileJointObservation x, fun i ↦ MarkedPoissonSample.spectralWindowCount (B i) x)

theorem measurable_poissonSampledAnchorProfileCountObservation {q : ℕ} {B : Fin q → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) : Measurable (poissonSampledAnchorProfileCountObservation B) :=
  measurable_poissonSampledAnchorProfileJointObservation.prodMk
    (Measurable.of_eval fun i ↦ MarkedPoissonSample.measurable_spectralWindowCount (hB i))

def BulkPeriodicSampledAnchorProfileCountConditionedLaw : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (q : ℕ) (B : Fin q → Set ℂ) (hB : ∀ i, MeasurableSet (B i)), (∀ i, Bornology.IsBounded (B i)) →
        ∀ C : Set (Fin q → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
            fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          (∀ᶠ n in atTop, 0 < (fullOrientedLineAnchorLaw (W n) (L n)).real (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) ∧
          Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
            (measurable_periodicSampledAnchorProfileCountObservation (s n) (z n) hB)
            (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
            (𝓝 (conditionedObservationLaw MarkedPoissonSample.law (measurable_poissonSampledAnchorProfileCountObservation hB)
              (poissonSpectralCountVectorEvent B C)))

theorem bulkPeriodicSampledAnchorProfileCountConditionedLaw_of_borelCoupling
    (hCoupling : BulkPeriodicSampledAnchorProfileBorelCoupling) : BulkPeriodicSampledAnchorProfileCountConditionedLaw := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q B hB hBb C hPosD
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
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
  let τ (p : FullAnchorCouplingSpace W L) := p.1.1
  let π n (p : FullAnchorCouplingSpace W L) := p.2 n
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν := MarkedPoissonSample.law
  have hτ : Measurable τ := measurable_fst.comp measurable_fst
  have hπ n : Measurable (π n) := (measurable_pi_apply n).comp measurable_snd
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp
    (hTarget.symm ▸ inferInstanceAs (IsProbabilityMeasure MarkedPoissonSample.law))
  let E n := sampledAnchorProfileCountVectorEvent (W := W n) (L := L n) (s n) (z n) B C
  let D := poissonSpectralCountVectorEvent B C
  have hE n : MeasurableSet (E n) := measurableSet_sampledAnchorProfileCountVectorEvent (s n) (z n) hB C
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
      scaledBandWindowCount (s n) (z n) (B i) (p.2 n).1 =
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
      change (fun i ↦ scaledBandWindowCount (s n) (z n) (B i) (p.2 n).1) ∈ C ↔
        (fun i ↦ MarkedPoissonSample.spectralWindowCount (B i) p.1.1) ∈ C
      rw [funext hn]
    simp [Set.mem_symmDiff, he]
  refine ⟨?_, ?_⟩
  · filter_upwards [hDiff.eventually (gt_mem_nhds hPos)] with n hn
    have hBound := (abs_measureReal_sub_le_measureReal_symmDiff (hE' n).nullMeasurableSet
      hD'.nullMeasurableSet).trans_lt hn
    rw [hMassE n] at hBound
    linarith only [(abs_lt.mp hBound).1]
  let A n := periodicSampledAnchorProfileCountObservation (W := W n) (L := L n) (s n) (z n) B
  have hA n : Measurable (A n) := measurable_periodicSampledAnchorProfileCountObservation (s n) (z n) hB
  let Z := poissonSampledAnchorProfileCountObservation B
  have hZ : Measurable Z := measurable_poissonSampledAnchorProfileCountObservation hB
  have hJoint : ∀ᵐ p ∂P, Tendsto (fun n ↦ A n (π n p)) atTop (𝓝 (Z (τ p))) := by
    filter_upwards [hAS, hCountsAS] with p hp hCounts
    have he : (fun n i ↦ scaledBandWindowCount (s n) (z n) (B i) (p.2 n).1) =ᶠ[atTop]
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

def BulkPeriodicSampledAnchorProfileCountConditionedCoupling : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    ∀ hW : (∀ n, 1 ≤ W n), ∀ hL : (∀ n, 4 ≤ L n), Tendsto (fun n ↦ W n * L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0) →
    ∀ (z : ℕ → ℂ), (∀ n, z n ∈ bulk δ) →
      ∀ (q : ℕ) (B : Fin q → Set ℂ), (∀ i, MeasurableSet (B i)) → (∀ i, Bornology.IsBounded (B i)) →
        ∀ C : Set (Fin q → ℕ), 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C) →
          let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
          let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
            fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
          let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
          ∃ P : Measure (FullAnchorCouplingSpace W L),
            P.map (fun p ↦ p.1.1) = cond MarkedPoissonSample.law (poissonSpectralCountVectorEvent B C) ∧
              (∀ n, P.map (fun p ↦ p.2 n) = conditionalInputLaw (fullOrientedLineAnchorLaw (W n) (L n))
                (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) ∧
              ∀ᵐ p ∂P, Tendsto (fun n ↦ periodicSampledAnchorProfileJointObservation (s n) (z n) (p.2 n))
                atTop (𝓝 (poissonSampledAnchorProfileJointObservation p.1.1)) ∧
                p.1.1 ∈ poissonSpectralCountVectorEvent B C ∧
                ∀ᶠ n in atTop, ∀ i, scaledBandWindowCount (s n) (z n) (B i) (p.2 n).1 =
                  MarkedPoissonSample.spectralWindowCount (B i) p.1.1

theorem bulkPeriodicSampledAnchorProfileCountConditionedCoupling_of_law
    (hLaw : BulkPeriodicSampledAnchorProfileCountConditionedLaw) : BulkPeriodicSampledAnchorProfileCountConditionedCoupling := by
  intro δ hδ hδ' W L hW hL hN hScale z hz q B hB hBb C hPos
  let : ∀ n, NeZero (L n) := fun n ↦ ⟨by have := hL n; omega⟩
  let : ∀ n, NeZero (Fintype.card (Site (W n) (L n))) :=
    fun n ↦ ⟨by rw [card_site]; exact (Nat.mul_pos (hW n) (NeZero.pos (L n))).ne'⟩
  let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
  obtain ⟨_, hWeak⟩ := hLaw δ hδ hδ' W L hW hL hN hScale z hz q B hB hBb C hPos
  let E n := sampledAnchorProfileCountVectorEvent (W := W n) (L := L n) (s n) (z n) B C
  let D := poissonSpectralCountVectorEvent B C
  let μ n := conditionalInputLaw (fullOrientedLineAnchorLaw (W n) (L n)) (E n)
  let ν := cond MarkedPoissonSample.law D
  have hNonzero : MarkedPoissonSample.law D ≠ 0 :=
    fun h ↦ hPos.ne' (by rw [measureReal_def, h, ENNReal.toReal_zero])
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure hNonzero
  let A n := periodicSampledAnchorProfileCountObservation (W := W n) (L := L n) (s n) (z n) B
  let Z := poissonSampledAnchorProfileCountObservation B
  have hA n : Measurable (A n) := measurable_periodicSampledAnchorProfileCountObservation (s n) (z n) hB
  have hZ : Measurable Z := measurable_poissonSampledAnchorProfileCountObservation hB
  have hQ : observationLaw ν hZ = conditionedObservationLaw MarkedPoissonSample.law hZ D := by
    apply ProbabilityMeasure.toMeasure_injective
    exact (conditionedObservationLaw_toMeasure_of_ne_zero MarkedPoissonSample.law hZ hNonzero).symm
  have hP n : observationLaw (μ n) (hA n) = conditionedObservationLaw
      (fullOrientedLineAnchorLaw (W n) (L n)) (hA n) (E n) :=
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
