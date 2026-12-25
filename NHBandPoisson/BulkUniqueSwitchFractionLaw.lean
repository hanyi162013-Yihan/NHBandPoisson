module

public import NHBandPoisson.BulkUniqueSwitchFractionObservation
public import NHBandPoisson.ConditionedObservationCouplingReadout

/-! At each fixed positive unfolded segment length with nonzero Poisson
one-switch probability, the two conditional matrix readouts converge to
the same fraction and displacement pair. -/

@[expose] public noncomputable section

open Function Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal symmDiff

namespace NHBandPoisson

open PlanarPoissonSample FiniteBorelObservation

set_option synthInstance.maxSize 1024

def bandBothUniqueSwitchEvent {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) : Set (BandMatrix W L) :=
  bandUniqueSwitchEvent s z r false ∩ bandUniqueSwitchEvent s z r true

def bandDifferentUniqueSwitchEvents {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) : Set (BandMatrix W L) :=
  bandUniqueSwitchEvent s z r false ∆ bandUniqueSwitchEvent s z r true

def bandJointUniqueSwitchFractionMark {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (A : BandMatrix W L) :
    SegmentSwitchMark × SegmentSwitchMark :=
  (bandUniqueSwitchFractionMark s z r false A,bandUniqueSwitchFractionMark s z r true A)

theorem measurable_bandJointUniqueSwitchFractionMark {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    Measurable (bandJointUniqueSwitchFractionMark (W := W) (L := L) s z r) :=
  (measurable_bandUniqueSwitchFractionMark s z r false).prodMk (measurable_bandUniqueSwitchFractionMark s z r true)

def bandJointConditionalUniqueSwitchFractionMarkProbability {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    ProbabilityMeasure (SegmentSwitchMark × SegmentSwitchMark) :=
  conditionedObservationLaw (matrixLaw W L) (measurable_bandJointUniqueSwitchFractionMark s z r)
    (bandBothUniqueSwitchEvent s z r)

def diagonalSwitchFractionMarkProbability (P : ProbabilityMeasure SegmentSwitchMark) :
    ProbabilityMeasure (SegmentSwitchMark × SegmentSwitchMark) :=
  P.map (fun m ↦ (m,m))

theorem continuous_diagonalSwitchFractionMarkProbability :
    Continuous diagonalSwitchFractionMarkProbability :=
  ProbabilityMeasure.continuous_map (continuous_id.prodMk continuous_id)

set_option maxHeartbeats 23000000 in
theorem tendsto_bandJointConditionalUniqueSwitchFractionMarkProbability
    (hOrder : BulkRingOpenOrderedSpectralCoupling)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r)
    (hR : 0 < law.real (poissonUniqueSwitchEvent r)) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real (bandBothUniqueSwitchEvent (s n) (z n) r)) atTop
      (𝓝 (law.real (poissonUniqueSwitchEvent r))) ∧
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real (bandDifferentUniqueSwitchEvents (s n) (z n) r)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (bandBothUniqueSwitchEvent (s n) (z n) r)) ∧
    Tendsto (fun n ↦ bandJointConditionalUniqueSwitchFractionMarkProbability
      (W := W n) (L := L n) (s n) (z n) r) atTop
      (𝓝 (diagonalSwitchFractionMarkProbability (conditionalUniqueSwitchFractionMarkProbability r))) := by
  intro s
  obtain ⟨P,hTarget,hSource,hSpec⟩ := hOrder δ hδ hδ' W L hW hL hN hScale z hz
  let Ω := (State × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let τ (p : Ω) := p.1.1
  let π n (p : Ω) := p.2 n
  let μ n := matrixLaw (W n) (L n)
  let D := poissonUniqueSwitchEvent r
  let E n v := bandUniqueSwitchEvent (W := W n) (L := L n) (s n) (z n) r v
  let G := poissonUniqueSwitchFractionMark r
  let F n v := bandUniqueSwitchFractionMark (W := W n) (L := L n) (s n) (z n) r v
  have hτ : MeasurePreserving τ P law := by
    refine ⟨measurable_fst.comp measurable_fst,?_⟩
    change P.map (Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map measurable_fst measurable_fst,hTarget,Measure.map_fst_prod,measure_univ,one_smul]
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd,hSource n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  have hD := measurableSet_poissonUniqueSwitchEvent r
  have hE n v : MeasurableSet (E n v) := measurableSet_bandUniqueSwitchEvent _ _ _ _
  have hG := measurable_poissonUniqueSwitchFractionMark r
  have hF n v : Measurable (F n v) := measurable_bandUniqueSwitchFractionMark _ _ _ _
  have hOn : ∀ᵐ p ∂P,
      (∀ v, Tendsto (fun n ↦ F n v (π n p)) atTop (𝓝 (G (τ p)))) ∧
      ∀ᶠ n in atTop, ∀ v, π n p ∈ E n v ↔ τ p ∈ D := by
    filter_upwards [ae_bandUnfoldedSegmentMarkObservation_on_orderedCoupling W L s z hN P hTarget hSpec hr,
      hτ.quasiMeasurePreserving.ae (ae_mem_poissonUniqueSwitchEvent_iff_mass_one r)] with p hp hDmass
    refine ⟨fun v ↦ ?_,hp.2.mono fun n hn v ↦ ?_⟩
    · have ha := tendsto_singleAtomReadout_of_eventually_mass_eq (0:SegmentSwitchMark)
        (tendsto_pi_nhds.mp hp.1 v) (hp.2.mono fun _ h ↦ (h v).1)
        (fun n ↦ directedSegmentSwitchObservation_eq_singleAtom_of_mass_one _ _ r)
        (directedSegmentSwitchObservation_eq_singleAtom_of_mass_one _ _ r)
      exact (((continuous_unitTimeSwitchMark r).comp continuous_centeredSegmentSwitchMark).continuousAt.tendsto).comp ha
    · change (bandSegmentTieTimes (s n) (z n) r (cutPairView (π n p) v)).ncard = 1 ↔ _
      rw [hDmass,← (hn v).1,(hn v).2]
      exact_mod_cast Iff.rfl
  have hBoth : ∀ᵐ p ∂P, Tendsto (fun n ↦ (F n false (π n p),F n true (π n p))) atTop
      (𝓝 (G (τ p),G (τ p))) ∧ ∀ᶠ n in atTop, π n p ∈ E n false ∩ E n true ↔ τ p ∈ D := by
    filter_upwards [hOn] with p hp
    exact ⟨(hp.1 false).prodMk_nhds (hp.1 true),hp.2.mono fun _ hn ↦ by
      rw [mem_inter_iff,hn false,hn true,and_self]⟩
  have hDifferent : ∀ᵐ p ∂P, ∀ᶠ n in atTop, π n p ∈ E n false ∆ E n true ↔ τ p ∈ (∅ : Set State) := by
    filter_upwards [hOn] with p hp
    filter_upwards [hp.2] with n hn
    simp only [Set.mem_symmDiff,hn false,hn true,Set.mem_empty_iff_false,and_not_self,or_self]
  have hFixed := tendsto_conditionedObservationLaw_readout_of_measurePreserving_coupling P μ law hπ hτ
    (fun n ↦ (hF n false).prodMk (hF n true)) (hG.prodMk hG)
    (fun n ↦ (hE n false).inter (hE n true)) hD hR (H := id) measurable_id 0
    (Eventually.of_forall fun _ _ ↦ continuous_id.continuousAt) hBoth
  have hOther := tendsto_measureReal_of_coupled_eventually_mem_iff P μ law hπ hτ
    (fun n ↦ (hE n false).symmDiff (hE n true)) MeasurableSet.empty hDifferent
  have hPosD : law D ≠ 0 := fun h ↦ hR.ne' (by simp [measureReal_def,D,h])
  refine ⟨hFixed.1,?_,hFixed.2.1,?_⟩
  · change Tendsto (fun n ↦ (μ n).real (E n false ∆ E n true)) atTop _
    simpa only [measureReal_empty] using hOther
  have hEq : conditionedObservationLaw law (hG.prodMk hG) D =
      diagonalSwitchFractionMarkProbability (conditionalUniqueSwitchFractionMarkProbability r) := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hPosD]
    change (cond law D).map (fun p ↦ (G p,G p)) =
      (conditionalUniqueSwitchFractionMarkProbability r : Measure SegmentSwitchMark).map (fun m ↦ (m,m))
    have hDiag : Measurable (fun m : SegmentSwitchMark ↦ (m,m)) := measurable_id.prodMk measurable_id
    rw [conditionalUniqueSwitchFractionMarkProbability,conditionedObservationLaw_toMeasure_of_ne_zero _ _ hPosD,
      Measure.map_map hDiag hG]
    rfl
  rw [← hEq]
  exact hFixed.2.2

end NHBandPoisson
