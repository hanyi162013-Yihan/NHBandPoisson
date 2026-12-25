module

public import NHBandPoisson.ProportionalPartitionBorelWindowCoupling
public import NHBandPoisson.ProportionalPartitionConditionalCounts
public import NHBandPoisson.ConditionedObservationLaw

/-! The joint restricted point process has a weak limit even when
conditioned on the periodic count taking a prescribed value. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Topology ENNReal BigOperators

namespace NHBandPoisson

variable {I : Type*} [Fintype I]

def periodicConfigurationTotalEvent (U : Set ℂ) (m : ℕ) :
    Set (Option (Option I) → PlanarVagueMeasure) :=
  {q | planarVagueWindowCount U (q (some none))=m}

theorem measurableSet_periodicConfigurationTotalEvent {U : Set ℂ} (hU : MeasurableSet U) (m : ℕ) :
    MeasurableSet (periodicConfigurationTotalEvent (I:=I) U m) :=
  ((measurable_planarVagueWindowCount hU).comp (measurable_pi_apply (some none))) (measurableSet_singleton m)

def conditionedPartitionWindowLaw (Q : ProbabilityMeasure (Option (Option I) → PlanarVagueMeasure))
    {U : Set ℂ} (hU : MeasurableSet U) (m : ℕ) : ProbabilityMeasure (Option (Option I) → PlanarVagueMeasure) :=
  conditionedObservationLaw (Q : Measure _) (measurable_restrictSpectralViews hU) (periodicConfigurationTotalEvent U m)

theorem proportionalRingOpenPartitionPoissonLaw_real_periodicConfigurationTotalEvent
    (p : I → Ioi (0:ℝ)) (hp : (∑ i,(p i:ℝ))=1) {U : Set ℂ}
    (hU : MeasurableSet U) (hUb : Bornology.IsBounded U) (m : ℕ) :
    (proportionalRingOpenPartitionPoissonLaw p : Measure (Option (Option I) → PlanarVagueMeasure)).real
      (periodicConfigurationTotalEvent U m)=(poissonMeasure (volume U).toNNReal).real {m} := by
  let Q := (proportionalRingOpenPartitionPoissonLaw p : Measure (Option (Option I) → PlanarVagueMeasure))
  let R := familyWindowCountVector (K:=Option (Option I)) (fun _ : Fin 1 ↦ U)
  have hR := measurable_familyWindowCountVector (K:=Option (Option I)) (fun _ : Fin 1 ↦ U) (fun _ ↦ hU)
  have hE : MeasurableSet (periodicWindowTotalEvent I m) := MeasurableSet.of_discrete
  change Q.real (R ⁻¹' periodicWindowTotalEvent I m)=_
  rw [measureReal_def,← Measure.map_apply hR hE,← measureReal_def]
  exact proportionalRingOpenSingleWindowCountLaw_real_total p hp hU hUb m

universe u

def BulkProportionalPartitionBorelWindowLaws : Prop :=
  ∀ δ : ℝ,0<δ → δ<1 → ∀ (W L : ℕ → ℕ),
    (∀ n,1≤W n) → (∀ n,4≤L n) → Tendsto (fun n ↦ W n*L n) atTop atTop →
    Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0) →
    ∀ (I : Type u) [Fintype I],∀ (P : ∀ n,OpenPathPartition (L n)) (e : ∀ n,I ≃ (P n).Leaf),
      (∀ n,(P n).minimumLength 4) →
      ∀ (p : I → Ioi (0:ℝ)),
        (∀ i,Tendsto (fun n ↦ ((P n).leafLength (e n i):ℝ)/(L n:ℝ)) atTop (𝓝 (p i:ℝ))) →
        ∀ (z : ℕ → ℂ),(∀ n,z n∈bulk δ) →
          ∀ (U : Set ℂ),∀ hU : MeasurableSet U,Bornology.IsBounded U →
            let s n := Real.sqrt (((W n*L n:ℕ):ℝ)*bulkMeanDensityLimit (W n) (z n))
            let Q n := ringOpenPartitionJointLaw (W:=W n) (P n) (e n) (s n) (z n)
            let Qlimit := proportionalRingOpenPartitionPoissonLaw p
            Tendsto (fun n ↦ (Q n).map (restrictSpectralViews U)) atTop (𝓝 (Qlimit.map (restrictSpectralViews U))) ∧
              ∀ m : ℕ,0<volume.real U →
                Tendsto (fun n ↦ conditionedPartitionWindowLaw (Q n) hU m) atTop
                  (𝓝 (conditionedPartitionWindowLaw Qlimit hU m))

set_option maxHeartbeats 2400000 in
theorem bulkProportionalPartitionBorelWindowLaws_of_coupling
    (hCoupling : BulkProportionalPartitionBorelWindowCoupling.{u}) :
    BulkProportionalPartitionBorelWindowLaws.{u} := by
  intro δ hδ hδ' W L hW hL hN hScale I _ P e hLeaf p hp z hz U hU hUb s Q Qlimit
  let Ω := ((I → PlanarPoissonSample.State) × ℝ) × (∀ n,BandMatrix (W n) (L n))
  let C := Option (Option I)
  obtain ⟨μ,hPoisson,hMatrix,hAE⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale I P e hLeaf p hp z hz U hU hUb
  let X (n : ℕ) (a : Ω) := ringOpenPartitionConfiguration (P n) (e n) (s n) (z n) (a.2 n)
  let Z (a : Ω) := proportionalPartitionPoissonSample p a.1.1
  let V := restrictSpectralViews (C:=C) U
  have hV : Measurable V := measurable_restrictSpectralViews hU
  have hProjection : Measurable (fun a : Ω ↦ a.1.1) := measurable_fst.comp measurable_fst
  have hMeas n : Measurable (fun a : Ω ↦ a.2 n) := (measurable_pi_apply n).comp measurable_snd
  have hX (n : ℕ) : MeasurePreserving (X n) μ (Q n) := by
    have hG := measurable_ringOpenPartitionConfiguration (W:=W n) (P n) (e n) (s n) (z n)
    refine ⟨hG.comp (hMeas n),?_⟩
    change μ.map (ringOpenPartitionConfiguration (P n) (e n) (s n) (z n) ∘ (fun a : Ω ↦ a.2 n))=_
    rw [← Measure.map_map hG (hMeas n),hMatrix n]
    rfl
  have hZ : MeasurePreserving Z μ Qlimit := by
    have hG := measurable_proportionalPartitionPoissonSample p
    refine ⟨hG.comp hProjection,?_⟩
    change μ.map (proportionalPartitionPoissonSample p ∘ (fun a : Ω ↦ a.1.1))=_
    rw [← Measure.map_map hG hProjection,hPoisson]
    exact map_proportionalPartitionPoissonSample p
  let : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZ.measurable.aemeasurable).mp (hZ.map_eq ▸ inferInstance)
  refine ⟨?_,?_⟩
  · have hWk := tendsto_observationLaw_of_ae_tendsto μ
      (fun n ↦ hV.comp (hX n).measurable) (hV.comp hZ.measurable) (hAE.mono fun a h ↦ h.1)
    have hMap (T : Ω → C → PlanarVagueMeasure) (D : ProbabilityMeasure (C → PlanarVagueMeasure))
        (hT : MeasurePreserving T μ D) :
        observationLaw μ (hV.comp hT.measurable)=D.map V := by
      apply ProbabilityMeasure.toMeasure_injective
      change μ.map (V ∘ T) = (D : Measure (C → PlanarVagueMeasure)).map V
      rw [← Measure.map_map hV hT.measurable,hT.map_eq]
    have hSource (n : ℕ) := hMap (X n) (Q n) (hX n)
    have hTarget := hMap Z Qlimit hZ
    simp_rw [hSource,hTarget] at hWk
    exact hWk
  · intro m hArea
    let E := periodicConfigurationTotalEvent (I:=I) U m
    have hE : MeasurableSet E := measurableSet_periodicConfigurationTotalEvent hU m
    have hP : 0<μ.real (Z ⁻¹' E) := by
      rw [measureReal_def,← Measure.map_apply hZ.measurable hE,hZ.map_eq,← measureReal_def]
      have hpSum := OpenPathPartition.sum_labeledLeafProportions L P e
        (fun n ↦ (by decide : 0<4).trans_le (hL n)) p hp
      change 0<(proportionalRingOpenPartitionPoissonLaw p : Measure (C → PlanarVagueMeasure)).real
        (periodicConfigurationTotalEvent U m)
      rw [proportionalRingOpenPartitionPoissonLaw_real_periodicConfigurationTotalEvent p hpSum hU hUb m,
        poissonMeasure_real_singleton]
      have ha : (0:ℝ)<((volume U).toNNReal:ℝ) := hArea
      positivity
    have hEvent : ∀ᵐ a ∂μ,Tendsto (fun n ↦ V (X n a)) atTop (𝓝 (V (Z a))) ∧
        ∀ᶠ n in atTop,(a∈X n ⁻¹' E ↔ a∈Z ⁻¹' E) := by
      filter_upwards [hAE] with a ha
      refine ⟨ha.1,?_⟩
      filter_upwards [ha.2] with n hn
      change (planarVagueWindowCount U (X n a (some none))=m) ↔
        (planarVagueWindowCount U (Z a (some none))=m)
      rw [hn (some none)]
    have hCond := tendsto_conditionedObservationLaw_of_ae_eventually_mem_iff μ
      (fun n ↦ hV.comp (hX n).measurable) (hV.comp hZ.measurable)
      (fun n ↦ (hX n).measurable hE) (hZ.measurable hE) hP hEvent
    have hSource (n : ℕ) := conditionedObservationLaw_comp_of_measurePreserving (hX n) hV hE
    have hTarget := conditionedObservationLaw_comp_of_measurePreserving hZ hV hE
    simp_rw [hSource,hTarget] at hCond
    exact hCond

end NHBandPoisson
