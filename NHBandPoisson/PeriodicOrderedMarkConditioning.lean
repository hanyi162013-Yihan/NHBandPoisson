module

public import NHBandPoisson.PeriodicOrderedMarkBorelCoupling
public import NHBandPoisson.PeriodicOrderedMarkPointProcess
public import NHBandPoisson.PeriodicSampledAnchorCountConditioning
public import NHBandPoisson.ProportionalPoissonConditionedPositions

/-! The full periodic ordered marks retain their vague limit after
conditioning on finitely many positive-probability Borel spectral counts. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal Topology symmDiff

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

set_option maxHeartbeats 1800000 in
theorem tendsto_periodicCountConditionedOrderedMarkPointProcessLaw
    {Y : Type*} [MeasurableSpace Y] [TopologicalSpace Y] [BorelSpace Y]
    [PseudoMetrizableSpace Y] [T2Space Y] [RegularSpace Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
    (hMean : UnfoldedWindowMeanLimit matrixLaw bulkMeanDensityLimit)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (W L : ℕ → ℕ)
    [∀ n, NeZero (L n)] [∀ n, NeZero (Fintype.card (Site (W n) (L n)))]
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ) (left : Bool)
    {m : ℕ} {B : Fin m → Set ℂ} (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i))
    (C : Set (Fin m → ℕ)) (hPos : 0 < MarkedPoissonSample.law.real (poissonSpectralCountVectorEvent B C))
    {T : ∀ n, FullAnchorInput (W n) (L n) → ℕ → Y} (hT : ∀ n, Measurable (T n))
    (Q : ProbabilityMeasure Y) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    (Tendsto (fun n ↦ observationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        ((measurable_periodicSampledAnchorProfileJointObservation (s n) (z n)).prodMk (hT n))) atTop
      (𝓝 ((observationLaw MarkedPoissonSample.law measurable_poissonSampledAnchorProfileJointObservation).prod
        (iidOrderedAnchorDirectionLaw Q)))) →
    Tendsto (fun n ↦ conditionedObservationLaw (fullOrientedLineAnchorLaw (W n) (L n))
        (measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n))
        (sampledAnchorProfileCountVectorEvent (s n) (z n) B C)) atTop
      (𝓝 (observationLaw ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id
          (poissonSpectralCountVectorEvent B C)) : Measure MarkedPoissonSample.State).prod
        (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))) (measurable_poissonAnchorDirectionPointProcess left))) := by
  intro s hWeak
  let B' (i : ℕ) := if hi : i < m then B ⟨i, hi⟩ else ∅
  have hB' i : MeasurableSet (B' i) := by dsimp [B']; split <;> first | exact hB _ | exact MeasurableSet.empty
  have hBb' i : Bornology.IsBounded (B' i) := by
    dsimp [B']; split <;> first | exact hBb _ | exact Bornology.isBounded_empty
  obtain ⟨P, hTarget, hFull, hAS⟩ :=
    exists_periodicOrderedMarkBorelCoupling hMean hδ hδ' W L hW hL hN hScale z hz B' hB' hBb' hT Q hWeak
  let S := ((MarkedPoissonSample.State × (ℕ → Y)) × ℝ) × (∀ n, FullAnchorInput (W n) (L n))
  let τ (p : S) := p.1.1
  let π n (p : S) := p.2 n
  let μ n := fullOrientedLineAnchorLaw (W n) (L n)
  let K := (iidOrderedAnchorDirectionLaw Q : Measure (ℕ → Y))
  let ν := MarkedPoissonSample.law.prod K
  have hτ : MeasurePreserving τ P ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hτ.measurable.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let F n := finitePeriodicOrderedMarkPointProcess left (s n) (z n) (T n)
  let G := poissonAnchorDirectionPointProcess (Y := Y) left
  have hF n : Measurable (F n) := measurable_finitePeriodicOrderedMarkPointProcess left (s n) (z n) (hT n)
  have hG : Measurable G := measurable_poissonAnchorDirectionPointProcess left
  let E n := sampledAnchorProfileCountVectorEvent (W := W n) (L := L n) (s n) (z n) B C
  let D₀ := poissonSpectralCountVectorEvent B C
  let D : Set (MarkedPoissonSample.State × (ℕ → Y)) := Prod.fst ⁻¹' D₀
  have hE n : MeasurableSet (E n) := measurableSet_sampledAnchorProfileCountVectorEvent (s n) (z n) hB C
  have hD₀ : MeasurableSet D₀ := measurableSet_poissonSpectralCountVectorEvent hB C
  have hD : MeasurableSet D := measurable_fst hD₀
  have hνPos : 0 < ν.real D := by
    have hM := (measurePreserving_fst (μ := MarkedPoissonSample.law) (ν := K)).map_eq
    change 0 < (ν (Prod.fst ⁻¹' D₀)).toReal
    rw [← Measure.map_apply measurable_fst hD₀, hM]
    exact hPos
  have hPPos : 0 < P.real (τ ⁻¹' D) := by
    change 0 < (P (τ ⁻¹' D)).toReal
    rw [← Measure.map_apply hτ.measurable hD, hτ.map_eq]
    exact hνPos
  have hDiff : Tendsto (fun n ↦ P.real ((π n ⁻¹' E n) ∆ (τ ⁻¹' D))) atTop (𝓝 0) := by
    apply tendsto_measureReal_zero_of_ae_eventually_notMem P
      (fun n ↦ (hπ n).measurable (hE n) |>.symmDiff (hτ.measurable hD))
    filter_upwards [hAS] with p hp
    have hCounts : ∀ᶠ n in atTop, ∀ i : Fin m,
        scaledBandWindowCount (s n) (z n) (B i) (p.2 n).1 =
          MarkedPoissonSample.spectralWindowCount (B i) p.1.1.1 := by
      apply eventually_all.mpr
      intro i
      simpa only [B', dite_eq_left i.isLt, Fin.eta] using hp.2 i.val
    filter_upwards [hCounts] with n hn
    have hEvt : p ∈ π n ⁻¹' E n ↔ p ∈ τ ⁻¹' D := by
      change (fun i ↦ scaledBandWindowCount (s n) (z n) (B i) (p.2 n).1) ∈ C ↔
        (fun i ↦ MarkedPoissonSample.spectralWindowCount (B i) p.1.1.1) ∈ C
      rw [funext hn]
    simp [Set.mem_symmDiff, hEvt]
  have hVague : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p))) := by
    filter_upwards [hAS, hτ.quasiMeasurePreserving.ae (ae_escapes_poissonAnchorDirectionPoints left Q)] with p hp he
    exact tendsto_finitePeriodicOrderedMarkPointProcess_of_orderedConvergence W L hN left s z T (π · p) (τ p) he hp.1
  have hCond := tendsto_conditionedObservationLaw_of_ae_tendsto_and_event_variation P
    (fun n ↦ (hF n).comp (hπ n).measurable) (hG.comp hτ.measurable)
    (fun n ↦ (hπ n).measurable (hE n)) (hτ.measurable hD) hPPos hVague hDiff
  have hRead n := conditionedObservationLaw_comp_of_measurePreserving (hπ n) (hF n) (hE n)
  have hTargetRead := conditionedObservationLaw_comp_of_measurePreserving hτ hG hD
  have hTargetLaw : conditionedObservationLaw ν hG D = observationLaw
      ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id D₀) :
        Measure MarkedPoissonSample.State).prod K) hG := by
    have hNZ₀ : MarkedPoissonSample.law D₀ ≠ 0 := fun he ↦ hPos.ne' ((congrArg ENNReal.toReal he).trans ENNReal.toReal_zero)
    have hNZ : ν D ≠ 0 := fun he ↦ hνPos.ne' (by simp [measureReal_def, he])
    apply ProbabilityMeasure.toMeasure_injective
    change (↑(conditionedObservationLaw ν hG D) : Measure _) =
      ((↑(conditionedObservationLaw MarkedPoissonSample.law measurable_id D₀) :
        Measure MarkedPoissonSample.State).prod K).map G
    rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hNZ,
      conditionedObservationLaw_toMeasure_of_ne_zero _ _ hNZ₀, Measure.map_id]
    rw [show cond ν D = (cond MarkedPoissonSample.law D₀).prod K from
      cond_prod_preimage_fst MarkedPoissonSample.law K D₀]
  simpa only [hRead, hTargetRead, hTargetLaw] using hCond

end NHBandPoisson
