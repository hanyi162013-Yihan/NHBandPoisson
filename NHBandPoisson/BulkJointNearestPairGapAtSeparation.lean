module

public import NHBandPoisson.BulkNearestPairGapAtSeparation
public import NHBandPoisson.ConditionedObservationCouplingReadout

/-! At fixed positive separation the ring and open cut share the
same limiting change event and the same conditional gap readout. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def bandBothDistinctNearestPairEvent {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) : Set (BandMatrix W L) :=
  bandDistinctNearestPairEvent s z r false ∩ bandDistinctNearestPairEvent s z r true

def bandDifferentNearestPairEvents {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) : Set (BandMatrix W L) :=
  bandDistinctNearestPairEvent s z r false ∆ bandDistinctNearestPairEvent s z r true

theorem measurableSet_bandDistinctNearestPairEvent {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) (v : Bool) :
    MeasurableSet (bandDistinctNearestPairEvent (W := W) (L := L) s z r v) := by
  have h := measurable_bandNearestPairAtUnfoldedSeparation (W := W) (L := L) s z r v
  exact (measurableSet_eq_fun (measurable_fst.comp h) (measurable_snd.comp h)).compl

abbrev NearestGapCoordinates := (ℝ × ℝ) × (ℝ × ℝ)

def bandJointConditionalNearestPairGapProbability {W L : ℕ} (s : ℝ) (z : ℂ) (r : ℝ) :
    ProbabilityMeasure (NearestGapCoordinates × NearestGapCoordinates) :=
  let h := PlanarPoissonSample.measurable_nearestPairGapCoordinates r
  conditionedObservationLaw (matrixLaw W L)
    ((h.comp (measurable_bandNearestPairAtUnfoldedSeparation s z r false)).prodMk
      (h.comp (measurable_bandNearestPairAtUnfoldedSeparation s z r true)))
    (bandBothDistinctNearestPairEvent s z r)

def diagonalNearestGapProbability (μ : ProbabilityMeasure NearestGapCoordinates) :
    ProbabilityMeasure (NearestGapCoordinates × NearestGapCoordinates) :=
  μ.map (fun p ↦ (p, p))

set_option maxHeartbeats 22000000 in
theorem tendsto_bandJointConditionalNearestPairGapProbability
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{0})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n*L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n*L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) {r : ℝ} (hr : 0 < r) :
    let s n := Real.sqrt (((W n*L n : ℕ) : ℝ)*bulkMeanDensityLimit (W n) (z n))
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real (bandBothDistinctNearestPairEvent (s n) (z n) r)) atTop
      (𝓝 (PlanarPoissonSample.nearestAtomDistanceDisagreement r)) ∧
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real (bandDifferentNearestPairEvents (s n) (z n) r)) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (bandBothDistinctNearestPairEvent (s n) (z n) r)) ∧
    Tendsto (fun n ↦ bandJointConditionalNearestPairGapProbability (W := W n) (L := L n) (s n) (z n) r)
      atTop (𝓝 (diagonalNearestGapProbability (PlanarPoissonSample.conditionalNearestPairGapProbability r))) := by
  intro s
  let a (_ : ℕ) (_ : Unit) := (0 : ℂ)
  let R (_ : ℕ) := (0 : ℝ)
  let d (_ : Unit) (j : Bool) : ℂ := if j then (r : ℂ) else 0
  let e (_ : ℕ) := d
  have hR (n : ℕ) : 0 ≤ R n := le_rfl
  have hA (n : ℕ) (c : Unit) : ‖a n c‖ ≤ R n := by simp [a, R]
  have hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n*L n) (2*R n+1)) atTop (𝓝 0) := by
    simpa [poissonObservationErrorScale, R] using hScale.sqrt.sqrt.const_mul (((1+1 : ℝ)^2)*Real.sqrt (1+1))
  have hSep (c c' : Unit) (h : c ≠ c') : Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop :=
    (h (Subsingleton.elim _ _)).elim
  have he (c : Unit) (i : Bool) : Tendsto (fun n ↦ e n c i) atTop (𝓝 (d c i)) := tendsto_const_nhds
  obtain ⟨P, hTarget, hSource, _, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale
    Unit a R hR hA hGrowth hSep z hz Bool d e he (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
    (fun _ _ ↦ Bornology.isBounded_empty) (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
  let Ω := ((Unit → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
  let π n (p : Ω) := p.2 n
  let τ (p : Ω) := p.1.1 ()
  let μ n := matrixLaw (W n) (L n)
  let ν := PlanarPoissonSample.law
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hSource n⟩
  have hτ : MeasurePreserving τ P ν :=
    (MeasurePreserving.mk (measurable_pi_apply () ) (map_independentPlanarPoissonSampleLaw_eval ())).comp
      ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  let F n view := bandNearestPairAtUnfoldedSeparation (W := W n) (L := L n) (s n) (z n) r view
  let E n view := bandDistinctNearestPairEvent (W := W n) (L := L n) (s n) (z n) r view
  let D := PlanarPoissonSample.distinctNearestPairEvent 0 (r : ℂ)
  let G := PlanarPoissonSample.nearestPairAt 0 (r : ℂ)
  let H := PlanarPoissonSample.nearestPairGapCoordinates r
  have hF n view : Measurable (F n view) := measurable_bandNearestPairAtUnfoldedSeparation _ _ _ _
  have hE n view : MeasurableSet (E n view) := measurableSet_bandDistinctNearestPairEvent _ _ _ _
  have hD : MeasurableSet D := PlanarPoissonSample.measurableSet_distinctNearestPairEvent _ _
  have hG : Measurable G := PlanarPoissonSample.measurable_nearestPairAt _ _
  have hH : Measurable H := PlanarPoissonSample.measurable_nearestPairGapCoordinates _
  have hPairs : ∀ᵐ p ∂P, ∀ view : Bool, Tendsto (fun n ↦ F n view (π n p)) atTop (𝓝 (G (τ p))) ∧
      ∀ᶠ n in atTop, π n p ∈ E n view ↔ τ p ∈ D := by
    filter_upwards [hAS] with p hp
    intro view
    have hRank (i : Bool) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hp view false).2.1 ((), i)) 0
    refine ⟨?_, ?_⟩
    · have h := ((hRank false).add (he () false)).prodMk_nhds ((hRank true).add (he () true))
      simpa [F, π, G, τ, bandNearestPairAtUnfoldedSeparation, PlanarPoissonSample.nearestPairAt,
        PlanarPoissonSample.nearestAtomAt, a, e, d, s] using h
    · filter_upwards [(hp view false).2.2.2.2 () false true 0 0] with n h
      have hEq : (F n view (π n p)).1 = (F n view (π n p)).2 ↔ (G (τ p)).1 = (G (τ p)).2 := by
        simpa [F, π, G, τ, bandNearestPairAtUnfoldedSeparation, PlanarPoissonSample.nearestPairAt,
          ringOpenClusteredAnchorRank, PlanarPoissonSample.nearestAtomAt, a, e, d, s] using h
      exact not_congr hEq
  have hBoth : ∀ᵐ p ∂P, Tendsto (fun n ↦ (F n false (π n p), F n true (π n p))) atTop
      (𝓝 (G (τ p), G (τ p))) ∧ ∀ᶠ n in atTop, π n p ∈ E n false ∩ E n true ↔ τ p ∈ D := by
    filter_upwards [hPairs] with p hp
    refine ⟨(hp false).1.prodMk_nhds (hp true).1, ?_⟩
    filter_upwards [(hp false).2, (hp true).2] with n h0 h1
    exact ⟨fun h ↦ h0.mp h.1, fun h ↦ ⟨h0.mpr h, h1.mpr h⟩⟩
  have hDifferent : ∀ᵐ p ∂P, ∀ᶠ n in atTop, π n p ∈ E n false ∆ E n true ↔ τ p ∈ (∅ : Set PlanarPoissonSample.State) := by
    filter_upwards [hPairs] with p hp
    filter_upwards [(hp false).2, (hp true).2] with n h0 h1
    rw [mem_symmDiff, h0, h1]
    simp
  have hNe : (0 : ℂ) ≠ (r : ℂ) := by exact_mod_cast hr.ne'.symm
  have hPos : 0 < ν.real D := PlanarPoissonSample.real_distinctNearestPairEvent_pos hNe
  have hCont : ∀ᵐ p ∂ν, p ∈ D →
      ContinuousAt (fun v : (ℂ × ℂ) × (ℂ × ℂ) ↦ (H v.1, H v.2)) (G p, G p) := by
    filter_upwards [PlanarPoissonSample.ae_continuousAt_nearestPairGapCoordinates_of_distinct 0 (r : ℂ) r]
      with p hp h
    have h₀ : ContinuousAt H (G p) := hp h
    have h₁ : ContinuousAt (H ∘ Prod.fst) (G p, G p) :=
      h₀.comp_of_eq (continuous_fst.continuousAt : ContinuousAt Prod.fst (G p, G p)) rfl
    have h₂ : ContinuousAt (H ∘ Prod.snd) (G p, G p) :=
      h₀.comp_of_eq (continuous_snd.continuousAt : ContinuousAt Prod.snd (G p, G p)) rfl
    exact h₁.prodMk h₂
  have h := tendsto_conditionedObservationLaw_readout_of_measurePreserving_coupling P μ ν hπ hτ
    (fun n ↦ (hF n false).prodMk (hF n true)) (hG.prodMk hG)
    (fun n ↦ (hE n false).inter (hE n true)) hD hPos
    ((hH.comp measurable_fst).prodMk (hH.comp measurable_snd)) 0 hCont hBoth
  have hOther := tendsto_measureReal_of_coupled_eventually_mem_iff P μ ν hπ hτ
    (fun n ↦ (hE n false).symmDiff (hE n true)) MeasurableSet.empty hDifferent
  have hMass : ν.real D = PlanarPoissonSample.nearestAtomDistanceDisagreement r := by
    change PlanarPoissonSample.law.real (PlanarPoissonSample.distinctNearestPairEvent 0 (r : ℂ)) = _
    rw [PlanarPoissonSample.real_distinctNearestPairEvent_eq, dist_zero_left, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
    rfl
  have hPosD : ν D ≠ 0 := fun hz ↦ hPos.ne' (by simp [measureReal_def, hz])
  refine ⟨?_, ?_, h.2.1, ?_⟩
  · exact hMass ▸ h.1
  · change Tendsto (fun n ↦ (μ n).real (E n false ∆ E n true)) atTop _
    simpa only [measureReal_empty] using hOther
  · have hGoal := h.2.2
    have hDiag : Measurable (fun p : NearestGapCoordinates ↦ (p, p)) :=
      measurable_id.prodMk measurable_id
    have hEq : conditionedObservationLaw ν
        (((hH.comp measurable_fst).prodMk (hH.comp measurable_snd)).comp (hG.prodMk hG)) D =
        diagonalNearestGapProbability (PlanarPoissonSample.conditionalNearestPairGapProbability r) := by
      apply ProbabilityMeasure.toMeasure_injective
      rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hPosD]
      change _ = (PlanarPoissonSample.conditionalNearestPairGapProbability r : Measure NearestGapCoordinates).map
        (fun p ↦ (p, p))
      rw [PlanarPoissonSample.conditionalNearestPairGapProbability_toMeasure hr]
      change Measure.map (fun p ↦ (H (G p), H (G p))) (ProbabilityTheory.cond ν D) =
        Measure.map (fun p ↦ (p, p)) (Measure.map (H ∘ G) (ProbabilityTheory.cond ν D))
      rw [Measure.map_map hDiag (hH.comp hG)]
      rfl
    rw [hEq] at hGoal
    exact hGoal

end NHBandPoisson
