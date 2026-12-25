module

public import NHBandPoisson.MovingClusteredNearestPairLimit
public import NHBandPoisson.ConditionedObservationContinuousReadout
public import NHBandPoisson.PoissonNearestGapContinuity
public import NHBandPoisson.PoissonNearestConditionalGapLaw

/-! At fixed positive unfolded separation, distinct nearest matrix
eigenvalues have the conditional Poisson law in scaled polar gaps. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology ENNReal

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

universe u

set_option maxHeartbeats 19500000 in
theorem tendsto_movingClusteredConditionalNearestGapLaw
    (hCoupling : BulkMovingClusteredRingOpenRankCoincidenceCoupling.{u})
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    (W L : ℕ → ℕ) (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 4 ≤ L n)
    (hN : Tendsto (fun n ↦ W n * L n) atTop atTop)
    (hScale : Tendsto (fun n ↦ poissonBandwidthRatio (W n) (W n * L n)) atTop (𝓝 0))
    {C : Type u} [Countable C] (a : ℕ → C → ℂ) (R : ℕ → ℝ)
    (hR : ∀ n, 0 ≤ R n) (hA : ∀ n c, ‖a n c‖ ≤ R n)
    (hGrowth : Tendsto (fun n ↦ poissonObservationErrorScale (W n) (W n * L n) (2 * R n + 1)) atTop (𝓝 0))
    (hSep : ∀ c c', c ≠ c' → Tendsto (fun n ↦ dist (a n c) (a n c')) atTop atTop)
    (z : ℕ → ℂ) (hz : ∀ n, z n ∈ bulk δ)
    {J : Type u} [Countable J] (d : C → J → ℂ) (e : ℕ → C → J → ℂ)
    (he : ∀ c j, Tendsto (fun n ↦ e n c j) atTop (𝓝 (d c j)))
    (view : Bool) (c : C) (j j' : J) {r : ℝ} (hr : 0 < r)
    (h₀ : d c j = 0) (h₁ : d c j' = (r : ℂ)) :
    let s n := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) (z n))
    let v n c := z n + a n c / (s n : ℂ)
    let w n (j : C × J) := v n j.1 + e n j.1 j.2 / (s n : ℂ)
    let F n (A : BandMatrix (W n) (L n)) :=
      (ringOpenClusteredAnchorRank (s n) (w n) (e n) A view c (j, 0),
       ringOpenClusteredAnchorRank (s n) (w n) (e n) A view c (j', 0))
    let hF n := (measurable_ringOpenClusteredAnchorRank (W := W n) (L := L n) (s n) (w n) (e n) view c (j, 0)).prodMk
      (measurable_ringOpenClusteredAnchorRank (W := W n) (L := L n) (s n) (w n) (e n) view c (j', 0))
    let E n := {A | (F n A).1 ≠ (F n A).2}
    let D := PlanarPoissonSample.distinctNearestPairEvent 0 (r : ℂ)
    let hG := PlanarPoissonSample.measurable_nearestPairAt 0 (r : ℂ)
    let hH := PlanarPoissonSample.measurable_nearestPairGapCoordinates r
    let Q := conditionedObservationLaw PlanarPoissonSample.law (hH.comp hG) D
    (∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (E n)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (matrixLaw (W n) (L n)) (hH.comp (hF n)) (E n)) atTop (𝓝 Q) ∧
      (Q : Measure ((ℝ × ℝ) × (ℝ × ℝ))) = PlanarPoissonSample.conditionalNearestPairGapLaw r := by
  intro s v w F hF E D hG hH Q
  have hrNe : (0 : ℂ) ≠ (r : ℂ) := by exact_mod_cast hr.ne'.symm
  have hNe : d c j ≠ d c j' := by rw [h₀, h₁]; exact hrNe
  have hPair := tendsto_movingClusteredNearestPairLaw hCoupling hδ hδ' W L hW hL hN hScale
    a R hR hA hGrowth hSep z hz d e he view c j j'
  have hPE : ∀ᶠ n in atTop, 0 < (matrixLaw (W n) (L n)).real (E n) := (hPair.2.2 hNe).1
  have hPos := PlanarPoissonSample.real_distinctNearestPairEvent_pos hrNe
  have hD₀ : PlanarPoissonSample.law D ≠ 0 := by
    intro h
    apply hPos.ne'
    change (PlanarPoissonSample.law D).toReal = 0
    simp [h]
  refine ⟨hPE, ?_, ?_⟩
  · obtain ⟨P, hTarget, hSource, _, hAS⟩ := hCoupling δ hδ hδ' W L hW hL hN hScale
      C a R hR hA hGrowth hSep z hz J d e he (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
      (fun _ _ ↦ Bornology.isBounded_empty) (fun _ _ ↦ ∅) (fun _ _ ↦ MeasurableSet.empty)
    let Ω := ((C → PlanarPoissonSample.State) × ℝ) × (∀ n, BandMatrix (W n) (L n))
    let π n (p : Ω) := p.2 n
    let τ (p : Ω) := p.1.1 c
    let μ n := matrixLaw (W n) (L n)
    let ν := PlanarPoissonSample.law
    let G := PlanarPoissonSample.nearestPairAt 0 (r : ℂ)
    let H := PlanarPoissonSample.nearestPairGapCoordinates r
    have hπ n : MeasurePreserving (π n) P (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hSource n⟩
    have hτ : MeasurePreserving τ P ν :=
      (MeasurePreserving.mk (measurable_pi_apply c) (map_independentPlanarPoissonSampleLaw_eval c)).comp
        ⟨measurable_fst.comp measurable_fst, hTarget⟩
    have : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
    let U n := π n ⁻¹' E n
    let V := τ ⁻¹' D
    have hE n : MeasurableSet (E n) :=
      (measurableSet_eq_fun (measurable_fst.comp (hF n)) (measurable_snd.comp (hF n))).compl
    have hD : MeasurableSet D := PlanarPoissonSample.measurableSet_distinctNearestPairEvent _ _
    have hU n : MeasurableSet (U n) := (hπ n).measurable (hE n)
    have hV : MeasurableSet V := hτ.measurable hD
    have hPV : 0 < P.real V := by
      change 0 < P.real (τ ⁻¹' D)
      rw [← map_measureReal_apply hτ.measurable hD, hτ.map_eq]
      exact hPos
    have hPU : ∀ᶠ n in atTop, P (U n) ≠ 0 := by
      filter_upwards [hPE] with n hn
      change P (π n ⁻¹' E n) ≠ 0
      rw [← Measure.map_apply (hπ n).measurable (hE n), (hπ n).map_eq]
      exact fun h ↦ hn.ne' (by simp [μ, measureReal_def, h])
    have hCont : ∀ᵐ p ∂P, p ∈ V → ContinuousAt H (G (τ p)) :=
      hτ.quasiMeasurePreserving.ae (PlanarPoissonSample.ae_continuousAt_nearestPairGapCoordinates_of_distinct 0 (r : ℂ) r)
    have hJoint : ∀ᵐ p ∂P, Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (G (τ p))) ∧
        ∀ᶠ n in atTop, p ∈ U n ↔ p ∈ V := by
      filter_upwards [hAS] with p hp
      have hRank (i : J) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (hp view false).2.1 (c, i)) 0
      refine ⟨?_, ?_⟩
      · have h := ((hRank j).add (he c j)).prodMk_nhds ((hRank j').add (he c j'))
        change Tendsto (fun n ↦ F n (π n p)) atTop (𝓝 (PlanarPoissonSample.nearestPairAt (d c j) (d c j') (τ p))) at h
        rwa [h₀, h₁] at h
      · filter_upwards [(hp view false).2.2.2.2 c j j' 0 0] with n hn
        change (F n (π n p)).1 = (F n (π n p)).2 ↔
          PlanarPoissonSample.nearestAtomAt (d c j) (τ p) = PlanarPoissonSample.nearestAtomAt (d c j') (τ p) at hn
        rw [h₀, h₁] at hn
        exact not_congr hn
    have h := tendsto_conditionedObservationLaw_readout_of_ae_eventually_mem_iff P
      (fun n ↦ (hF n).comp (hπ n).measurable) (hG.comp hτ.measurable) hU hV hPU hPV H hH 0 hCont hJoint
    have hSourceLaw n := conditionedObservationLaw_comp_of_measurePreserving (hπ n) (hH.comp (hF n)) (hE n)
    have hTargetLaw := conditionedObservationLaw_comp_of_measurePreserving hτ (hH.comp hG) hD
    simpa only [U, V, hSourceLaw, hTargetLaw] using h
  · rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ hD₀]
    rfl

end NHBandPoisson
