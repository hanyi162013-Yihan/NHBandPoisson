module

public import NHBandPoisson.OrderedProfileCountObservation
public import NHBandPoisson.OrderedProfileMarkPointProcess
public import NHBandPoisson.ConditionedObservationLaw

/-! A jointly observed discrete count vector allows conditioning
the vague law of ordered marks on arbitrary positive-probability events. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

open LocallyFiniteBorelObservation

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T1Space Y]
variable {m : ℕ}

def forgetOrderedProfileCounts (x : OrderedProfileCountObservation m × (ℕ → Y)) :
    OrderedSampledAnchorProfiles × (ℕ → Y) :=
  (x.1.1, x.2)

theorem continuous_forgetOrderedProfileCounts : Continuous (forgetOrderedProfileCounts (Y := Y) (m := m)) :=
  (continuous_fst.comp continuous_fst).prodMk continuous_snd

def orderedProfileCountMarkEvent (C : Set (Fin m → ℕ)) : Set (OrderedProfileCountObservation m × (ℕ → Y)) :=
  {x | x.1.2 ∈ C}

theorem measurableSet_orderedProfileCountMarkEvent (C : Set (Fin m → ℕ)) :
    MeasurableSet (orderedProfileCountMarkEvent (Y := Y) C) :=
  (measurable_snd.comp measurable_fst) (MeasurableSet.of_discrete : MeasurableSet C)

set_option maxHeartbeats 1800000 in
theorem tendsto_periodicConditionedOrderedProfileMarkPointProcessLaw_of_event
    [PseudoMetrizableSpace Y] [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i))
    {T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → Y} (hT : ∀ n, Measurable (T n))
    {Q : ProbabilityMeasure (OrderedProfileCountObservation m × (ℕ → Y))}
    (hQ : Q.map Prod.fst = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB))
    (hWeak : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      ((measurable_periodicOrderedProfileCountObservation (s n) (z n) hB).prodMk (hT n))) atTop (𝓝 Q))
    (E : ∀ n, Set (FullAnchorInput (W n) (L n))) (hE : ∀ n, MeasurableSet (E n))
    (D : Set (OrderedProfileCountObservation m × (ℕ → Y))) (hD : MeasurableSet D)
    (hPos : 0 < (Q : Measure (OrderedProfileCountObservation m × (ℕ → Y))).real D)
    (hEvent : ∀ᵐ y ∂(Q : Measure (OrderedProfileCountObservation m × (ℕ → Y))),
      ∀ x : ∀ n, FullAnchorInput (W n) (L n),
        Tendsto (fun n ↦ (periodicOrderedProfileCountObservation (s n) (z n) B (x n), T n (x n)))
          atTop (𝓝 y) → ∀ᶠ n in atTop, (x n ∈ E n ↔ y ∈ D)) :
    Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n))
      (E n))
      atTop (𝓝 (conditionedObservationLaw (Q : Measure (OrderedProfileCountObservation m × (ℕ → Y)))
        ((measurable_orderedProfileMarkPointProcess left).comp continuous_forgetOrderedProfileCounts.measurable)
        D)) := by
  let Z := OrderedProfileCountObservation m × (ℕ → Y)
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let ν : Measure Z := Q
  let R := forgetOrderedProfileCounts (Y := Y) (m := m)
  have hR : Continuous R := continuous_forgetOrderedProfileCounts
  let A n (x : FullAnchorInput (W n) (L n)) := (periodicOrderedProfileCountObservation (s n) (z n) B x, T n x)
  have hA n : Measurable (A n) := (measurable_periodicOrderedProfileCountObservation (s n) (z n) hB).prodMk (hT n)
  have hId : observationLaw ν (measurable_id (α := Z)) = Q :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  obtain ⟨P, hTarget, hFull, hAS⟩ :=
    exists_fullSequenceObservationCoupling_of_pseudometrizable μ ν A hA id measurable_id (hId.symm ▸ hWeak)
  let S := (Z × ℝ) × (∀ n, FullAnchorInput (W n) (L n))
  let τ (p : S) := p.1.1
  let π n (p : S) := p.2 n
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let Q₀ := observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB)
  have hMP : MeasurePreserving Prod.fst ν (Q₀ : Measure (OrderedProfileCountObservation m)) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hQ⟩
  have hPPos : 0 < P.real (τ ⁻¹' D) := by
    change 0 < (P (τ ⁻¹' D)).toReal
    rw [hτ.measure_preimage hD.nullMeasurableSet]
    exact hPos
  have hQProj : (Q.map R).map Prod.fst =
      observationLaw MarkedPoissonSample.law measurable_poissonOrderedSampledAnchorProfiles := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((ν.map R).map Prod.fst) = _
    rw [Measure.map_map measurable_fst hR.measurable,
      show Prod.fst ∘ R = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, hMP.map_eq]
    change ((MarkedPoissonSample.law.map (poissonOrderedProfileCountObservation B)).map Prod.fst) = _
    rw [Measure.map_map measurable_fst (measurable_poissonOrderedProfileCountObservation hB)]
    rfl
  have hRMP : MeasurePreserving R ν ((Q.map R) : Measure (OrderedSampledAnchorProfiles × (ℕ → Y))) :=
    ⟨hR.measurable, rfl⟩
  have hEsc := hτ.quasiMeasurePreserving.ae (hRMP.quasiMeasurePreserving.ae
    (ae_escapes_orderedProfileMarkPoints_of_poisson_marginal left (Q.map R) hQProj))
  let F n := finitePeriodicOrderedMarkPointProcess left (s n) (z n) (T n)
  let G := orderedProfileMarkPointProcess left ∘ R
  have hF n : Measurable (F n) := measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n)
  have hG : Measurable G := (measurable_orderedProfileMarkPointProcess left).comp hR.measurable
  have hBoth : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p))) ∧
      ∀ᶠ n in atTop, (p ∈ π n ⁻¹' E n ↔ p ∈ τ ⁻¹' D) := by
    filter_upwards [hAS, hEsc, hτ.quasiMeasurePreserving.ae hEvent] with x hx he hEvent'
    have hOrdered : Tendsto (fun n ↦ A n (π n x)) atTop (𝓝 (τ x)) := hx
    exact ⟨tendsto_finitePeriodicOrderedMarkPointProcess_of_profileConvergence W L hN left s z T
      (π · x) (R (τ x)) he (hR.continuousAt.tendsto.comp hOrdered),
      hEvent' (π · x) hOrdered⟩
  have hCond := tendsto_conditionedObservationLaw_of_ae_eventually_mem_iff P
    (fun n ↦ (hF n).comp (hπ n).measurable) (hG.comp hτ.measurable)
    (fun n ↦ (hπ n).measurable (hE n)) (hτ.measurable hD) hPPos hBoth
  have hRead n := conditionedObservationLaw_comp_of_measurePreserving (hπ n) (hF n) (hE n)
  have hTargetRead := conditionedObservationLaw_comp_of_measurePreserving hτ hG hD
  simpa only [hRead, hTargetRead] using hCond

set_option maxHeartbeats 1800000 in
theorem tendsto_periodicCountConditionedOrderedProfileMarkPointProcessLaw
    [PseudoMetrizableSpace Y] [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (W L : ℕ → ℕ) [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop) (left : Bool) (s : ℕ → ℝ) (z : ℕ → ℂ)
    {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (C : Set (Fin m → ℕ))
    (hPos : 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C))
    {T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → Y} (hT : ∀ n, Measurable (T n))
    {Q : ProbabilityMeasure (OrderedProfileCountObservation m × (ℕ → Y))}
    (hQ : Q.map Prod.fst = observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB))
    (hWeak : Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      ((measurable_periodicOrderedProfileCountObservation (s n) (z n) hB).prodMk (hT n))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
      (measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n))
      (sampledAnchorProfileCountVectorEvent (s n) (z n) B C))
      atTop (𝓝 (conditionedObservationLaw (Q : Measure (OrderedProfileCountObservation m × (ℕ → Y)))
        ((measurable_orderedProfileMarkPointProcess left).comp continuous_forgetOrderedProfileCounts.measurable)
        (orderedProfileCountMarkEvent C))) := by
  let E n := sampledAnchorProfileCountVectorEvent (W := W n) (L := L n) (s n) (z n) B C
  let D := orderedProfileCountMarkEvent (Y := Y) C
  have hD : MeasurableSet D := measurableSet_orderedProfileCountMarkEvent C
  have hE n : MeasurableSet (E n) := measurableSet_sampledAnchorProfileCountVectorEvent (s n) (z n) hB C
  let Q₀ := observationLaw MarkedPoissonSample.law (measurable_poissonOrderedProfileCountObservation hB)
  have hMP : MeasurePreserving Prod.fst
      (Q : Measure (OrderedProfileCountObservation m × (ℕ → Y))) (Q₀ : Measure (OrderedProfileCountObservation m)) :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure hQ⟩
  have hνPos : 0 < (Q : Measure (OrderedProfileCountObservation m × (ℕ → Y))).real D := by
    change 0 < ((Q : Measure (OrderedProfileCountObservation m × (ℕ → Y)))
      (Prod.fst ⁻¹' (Prod.snd ⁻¹' C))).toReal
    have hCount : MeasurableSet (Prod.snd ⁻¹' C : Set (OrderedProfileCountObservation m)) :=
      measurable_snd MeasurableSet.of_discrete
    rw [hMP.measure_preimage hCount.nullMeasurableSet]
    change 0 < (MarkedPoissonSample.law.map (poissonOrderedProfileCountObservation B)
      (Prod.snd ⁻¹' C)).toReal
    rwa [Measure.map_apply (measurable_poissonOrderedProfileCountObservation hB) hCount]
  apply tendsto_periodicConditionedOrderedProfileMarkPointProcessLaw_of_event W L hN left s z hB hT hQ hWeak E hE D hD hνPos
  filter_upwards with y
  intro x hx
  have hCount := hx.fst_nhds.snd_nhds.eventually
    ((isOpen_discrete ({y.1.2} : Set (Fin m → ℕ))).mem_nhds (mem_singleton _))
  filter_upwards [hCount] with n hn
  change (fun i ↦ scaledBandWindowCount (s n) (z n) (B i) (x n).1) ∈ C ↔ y.1.2 ∈ C
  change (fun i ↦ scaledBandWindowCount (s n) (z n) (B i) (x n).1) ∈ ({y.1.2} : Set (Fin m → ℕ)) at hn
  rw [mem_singleton_iff.mp hn]

end NHBandPoisson
