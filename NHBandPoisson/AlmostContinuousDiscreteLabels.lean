module

public import NHBandPoisson.ObservationCouplingConditionedLabels
public import NHBandPoisson.WeakObservationAlmostSureCoupling

/-! Discrete labels that are continuous almost surely at the limiting law
converge in total variation. Every positive label event preserves weak convergence. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

set_option maxHeartbeats 5500000 in
theorem tendsto_discreteLabelLaw_of_ae_continuous
    {Y K : Type*}
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [SeparableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K]
    [DiscreteMeasurableSpace K] [BorelSpace (Y × K)]
    (P : ℕ → ProbabilityMeasure Y) (Q : ProbabilityMeasure Y) (hWeak : Tendsto P atTop (𝓝 Q))
    {U : Y → K} (hU : Measurable U) (hC : ∀ᵐ x ∂(Q : Measure Y), ContinuousAt U x) :
    TendstoUniformly (fun n E ↦ ((P n : Measure Y).map U).real E)
      (fun E ↦ ((Q : Measure Y).map U).real E) atTop ∧
    ∀ E : Set K, 0 < (Q : Measure Y).real (U ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (P n : Measure Y).real (U ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (P n : Measure Y) (measurable_id.prodMk hU) (U ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw (Q : Measure Y) (measurable_id.prodMk hU) (U ⁻¹' E))) := by
  let μ n : Measure Y := P n
  let ν : Measure Y := Q
  have hObs n : observationLaw (μ n) measurable_id = P n :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hTargetObs : observationLaw ν measurable_id = Q :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hW : Tendsto (fun n ↦ observationLaw (μ n) measurable_id) atTop (𝓝 (observationLaw ν measurable_id)) := by
    rw [hTargetObs]
    exact hWeak.congr fun n ↦ (hObs n).symm
  obtain ⟨ρ, hTarget, hFull, hAS⟩ := exists_fullSequenceObservationCoupling_of_pseudometrizable
    μ ν (fun _ ↦ id) (fun _ ↦ measurable_id) id measurable_id hW
  let S := (Y × ℝ) × (ℕ → Y)
  let τ (p : S) := p.1.1
  let π (n : ℕ) (p : S) := p.2 n
  have hτ : MeasurePreserving τ ρ ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ n : MeasurePreserving (π n) ρ (μ n) := ⟨(measurable_pi_apply n).comp measurable_snd, hFull n⟩
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  have hJoint : ∀ᵐ p ∂ρ, Tendsto (fun n ↦ π n p) atTop (𝓝 (τ p)) ∧
      ∀ᶠ n in atTop, U (π n p) = U (τ p) := by
    filter_upwards [hAS, hτ.quasiMeasurePreserving.ae hC] with p hp hc
    refine ⟨hp, ?_⟩
    exact (hc.tendsto.comp hp).eventually
      ((isOpen_discrete ({U (τ p)} : Set K)).mem_nhds (mem_singleton _))
  refine ⟨tendstoUniformly_labelLaw_of_ae_eventually_eq ρ μ ν hπ hτ (fun _ ↦ hU) hU
    (hJoint.mono fun _ hp ↦ hp.2), ?_⟩
  intro E hPos
  exact tendsto_conditionedObservation_with_discreteLabel_of_coupling ρ μ ν hπ hτ
    (fun _ ↦ measurable_id) measurable_id (fun _ ↦ hU) hU hJoint E hPos

end NHBandPoisson
