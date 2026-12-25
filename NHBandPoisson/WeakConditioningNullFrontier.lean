module

public import NHBandPoisson.WeakObservationAlmostSureCoupling
public import NHBandPoisson.ConditionedObservationLaw
public import NHBandPoisson.BoundaryMembershipStability
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! A positive conditioning event with null limiting boundary
preserves weak convergence of continuous readouts. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped Topology ENNReal

namespace NHBandPoisson

set_option maxHeartbeats 3000000 in
theorem tendsto_conditionedObservationLaw_of_weak_of_null_frontier {X Y : Type*}
    [PseudoMetricSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X) (hLaw : Tendsto P atTop (𝓝 Q))
    {E : Set X} (hE : MeasurableSet E) (hNull : (Q:Measure X) (frontier E) = 0)
    (hPos : 0 < (Q:Measure X).real E) {T : X → Y} (hT : Continuous T) :
    Tendsto (fun n ↦ conditionedObservationLaw (P n:Measure X) hT.measurable E) atTop
      (𝓝 (conditionedObservationLaw (Q:Measure X) hT.measurable E)) := by
  let A (n : ℕ) := (P n:Measure X)
  let B := (Q:Measure X)
  have hBase : Tendsto (fun n ↦ observationLaw (A n) (measurable_id (α:=X))) atTop
      (𝓝 (observationLaw B (measurable_id (α:=X)))) := by
    have hId (R : ProbabilityMeasure X) : observationLaw (R:Measure X) measurable_id = R := by
      apply ProbabilityMeasure.toMeasure_injective
      exact Measure.map_id
    simpa only [A,B,hId] using hLaw
  obtain ⟨M,hM,hSrc,hConv⟩ :=
    exists_fullSequenceObservationCoupling_of_weak A B (fun _ : ℕ ↦ id)
      (fun _ ↦ measurable_id) id measurable_id hBase
  let Z (p : (X × ℝ) × (ℕ → X)) := p.1.1
  let U (n : ℕ) (p : (X × ℝ) × (ℕ → X)) := p.2 n
  have hZ : MeasurePreserving Z M B := ⟨measurable_fst.comp measurable_fst,hM⟩
  have hU (n : ℕ) : MeasurePreserving (U n) M (A n) := ⟨(measurable_pi_apply n).comp measurable_snd,hSrc n⟩
  have hMP : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff hZ.measurable.aemeasurable).mp (hZ.map_eq.symm ▸ inferInstance)
  have hEvent : 0 < M.real (Z ⁻¹' E) := by
    rw [measureReal_def,← Measure.map_apply hZ.measurable hE,hZ.map_eq]
    exact hPos
  have hAvoid : ∀ᵐ p ∂M, Z p ∉ frontier E := by
    have hNull' : M (Z ⁻¹' frontier E) = 0 := by
      rw [← Measure.map_apply hZ.measurable isClosed_frontier.measurableSet,hZ.map_eq]
      exact hNull
    exact ae_iff.mpr (by simpa only [Set.preimage,not_not] using hNull')
  have hAS : ∀ᵐ p ∂M, Tendsto (fun n ↦ T (U n p)) atTop (𝓝 (T (Z p))) ∧
      ∀ᶠ n in atTop, p ∈ U n ⁻¹' E ↔ p ∈ Z ⁻¹' E := by
    filter_upwards [hConv,hAvoid] with p hp hB
    exact ⟨(hT.tendsto (Z p)).comp hp,eventually_mem_iff_of_tendsto_of_notMem_frontier hp hB⟩
  have h := tendsto_conditionedObservationLaw_of_ae_eventually_mem_iff M
    (fun n ↦ hT.measurable.comp (hU n).measurable) (hT.measurable.comp hZ.measurable)
    (fun n ↦ (hU n).measurable hE) (hZ.measurable hE) hEvent hAS
  have he (n : ℕ) : conditionedObservationLaw M (hT.measurable.comp (hU n).measurable) (U n ⁻¹' E) =
      conditionedObservationLaw (A n) hT.measurable E :=
    conditionedObservationLaw_comp_of_measurePreserving (hU n) hT.measurable hE
  rw [conditionedObservationLaw_comp_of_measurePreserving hZ hT.measurable hE] at h
  exact h.congr he

theorem conditionedObservationLaw_prod_snd_of_ne_zero {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (P : ProbabilityMeasure X) (Q : ProbabilityMeasure Y) {E : Set X} (hE : MeasurableSet E)
    (hPos : (P:Measure X) E ≠ 0) :
    conditionedObservationLaw ((P.prod Q):Measure (X × Y)) measurable_snd (E ×ˢ (univ:Set Y)) = Q := by
  apply ProbabilityMeasure.toMeasure_injective
  let A := (P:Measure X)
  let B := (Q:Measure Y)
  let D := E ×ˢ (univ:Set Y)
  have hD : MeasurableSet D := hE.prod MeasurableSet.univ
  have hMass : ((P.prod Q):Measure (X × Y)) D = A E := by
    change (A.prod B) (E ×ˢ univ) = _
    rw [Measure.prod_prod,measure_univ,mul_one]
  rw [conditionedObservationLaw_toMeasure_of_ne_zero _ _ (hMass.trans_ne hPos)]
  apply Measure.ext
  intro S hS
  rw [Measure.map_apply measurable_snd hS,cond_apply hD,hMass]
  change (A E)⁻¹*(A.prod B) (D ∩ Prod.snd ⁻¹' S) = B S
  have he : D ∩ Prod.snd ⁻¹' S = E ×ˢ S := by
    ext p
    simp [D]
  rw [he,Measure.prod_prod,← mul_assoc,ENNReal.inv_mul_cancel hPos (measure_ne_top _ _),one_mul]

end NHBandPoisson
