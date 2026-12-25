module

public import NHBandPoisson.AlmostContinuousDiscreteLabels

/-! A fixed independent factor can carry arbitrary measurable labels
while the other factor varies weakly. Use the same fixed sample throughout
a coupling so no continuity in the fixed factor's labels is needed. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

set_option synthInstance.maxSize 1024

namespace NHBandPoisson

def finiteBorelMembershipReadout {Y : Type*} {a : ℕ} (B : Fin a → Set Y)
    (p : Y) : Fin a → Bool := by
  classical
  exact fun j ↦ decide (p ∈ B j)

theorem measurable_finiteBorelMembershipReadout {Y : Type*} [MeasurableSpace Y] {a : ℕ} {B : Fin a → Set Y}
    (hB : ∀ j, MeasurableSet (B j)) : Measurable (finiteBorelMembershipReadout B) := by
  apply measurable_pi_iff.mpr
  intro j
  apply measurable_to_bool
  convert hB j using 1
  ext p
  simp [finiteBorelMembershipReadout]

set_option maxHeartbeats 9500000 in
theorem tendsto_productDiscreteLabelLaw_of_fixedFactor
    {X Y K J : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace K] [DiscreteTopology K] [Countable K] [MeasurableSpace K] [BorelSpace K] [DiscreteMeasurableSpace K]
    [TopologicalSpace J] [DiscreteTopology J] [Countable J] [MeasurableSpace J] [BorelSpace J] [DiscreteMeasurableSpace J]
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X) (hWeak : Tendsto P atTop (𝓝 Q))
    (R : ProbabilityMeasure Y) {c : X → K} (hc : Continuous c) {f : Y → J} (hf : Measurable f) :
    let U := Prod.map c f
    let hU := hc.measurable.prodMap hf
    let μ n := (P n : Measure X).prod (R : Measure Y)
    let ν := (Q : Measure X).prod (R : Measure Y)
    TendstoUniformly (fun n E ↦ ((μ n).map U).real E) (fun E ↦ (ν.map U).real E) atTop ∧
    ∀ E : Set (K × J), 0 < ν.real (U ⁻¹' E) →
      (∀ᶠ n in atTop, 0 < (μ n).real (U ⁻¹' E)) ∧
      Tendsto (fun n ↦ conditionedObservationLaw (μ n) (measurable_id.prodMk hU) (U ⁻¹' E))
        atTop (𝓝 (conditionedObservationLaw ν (measurable_id.prodMk hU) (U ⁻¹' E))) := by
  intro U hU μ ν
  let α (n : ℕ) : Measure X := P n
  let β : Measure X := Q
  have h₁ n : observationLaw (α n) measurable_id = P n :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have h₂ : observationLaw β measurable_id = Q :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hObs : Tendsto (fun n ↦ observationLaw (α n) measurable_id) atTop (𝓝 (observationLaw β measurable_id)) := by
    rw [h₂]
    exact hWeak.congr fun n ↦ (h₁ n).symm
  obtain ⟨ρ, hTarget, hSource, hAS⟩ := exists_fullSequenceObservationCoupling_of_pseudometrizable
    α β (fun _ ↦ id) (fun _ ↦ measurable_id) id measurable_id hObs
  let S := (X × ℝ) × (ℕ → X)
  let τ₀ (p : S) := p.1.1
  let π₀ (n : ℕ) (p : S) := p.2 n
  have hτ₀ : MeasurePreserving τ₀ ρ β := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ₀ (n : ℕ) : MeasurePreserving (π₀ n) ρ (α n) :=
    ⟨(measurable_pi_apply n).comp measurable_snd, hSource n⟩
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hτ₀.aemeasurable).mp (hTarget.symm ▸ inferInstance)
  let π (n : ℕ) : S × Y → X × Y := Prod.map (π₀ n) id
  let τ : S × Y → X × Y := Prod.map τ₀ id
  let κ := ρ.prod (R : Measure Y)
  have hπ n : MeasurePreserving (π n) κ (μ n) := (hπ₀ n).prod (MeasurePreserving.id _)
  have hτ : MeasurePreserving τ κ ν := hτ₀.prod (MeasurePreserving.id _)
  have hFirst : MeasurePreserving (Prod.fst : S × Y → S) κ ρ := measurePreserving_fst
  have hJoint : ∀ᵐ p ∂κ, Tendsto (fun n ↦ π n p) atTop (𝓝 (τ p)) ∧
      ∀ᶠ n in atTop, U (π n p) = U (τ p) := by
    filter_upwards [hFirst.quasiMeasurePreserving.ae hAS] with p hp
    have h : Tendsto (fun n ↦ π₀ n p.1) atTop (𝓝 (τ₀ p.1)) := hp
    have hLabel : ∀ᶠ n in atTop, c (π₀ n p.1) = c (τ₀ p.1) := by
      have hcT := hc.continuousAt.tendsto.comp h
      exact hcT.eventually ((isOpen_discrete ({c (τ₀ p.1)} : Set K)).mem_nhds (mem_singleton _))
    refine ⟨h.prodMk_nhds tendsto_const_nhds, ?_⟩
    filter_upwards [hLabel] with n hn
    exact Prod.ext hn rfl
  refine ⟨tendstoUniformly_labelLaw_of_ae_eventually_eq κ μ ν hπ hτ (fun _ ↦ hU) hU
    (hJoint.mono fun _ hp ↦ hp.2), ?_⟩
  intro E hPos
  exact tendsto_conditionedObservation_with_discreteLabel_of_coupling κ μ ν hπ hτ
    (fun _ ↦ measurable_id) measurable_id (fun _ ↦ hU) hU hJoint E hPos

end NHBandPoisson
