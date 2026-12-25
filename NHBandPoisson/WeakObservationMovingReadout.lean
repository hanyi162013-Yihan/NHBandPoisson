module

public import NHBandPoisson.WeakObservationAlmostSureCoupling
public import NHBandPoisson.WeakObservationLawStability

/-! A sequence of measurable readouts may vary with the input law
if it converges along every input sequence at almost every limit point. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory TopologicalSpace
open scoped Topology

namespace NHBandPoisson

theorem tendsto_probabilityMeasure_map_of_ae_movingReadout
    {X Y : Type*}
    [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (P : ℕ → ProbabilityMeasure X) (Q : ProbabilityMeasure X)
    {H : ℕ → X → Y} {G : X → Y} (hH : ∀ n, Measurable (H n)) (hG : Measurable G)
    (h : Tendsto P atTop (𝓝 Q))
    (hCont : ∀ᵐ x ∂(Q : Measure X), ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) →
      Tendsto (fun n ↦ H n (u n)) atTop (𝓝 (G x))) :
    Tendsto (fun n ↦ (P n).map (H n)) atTop (𝓝 (Q.map G)) := by
  let μ (n : ℕ) := (P n : Measure X)
  let ν := (Q : Measure X)
  have hId (U : ProbabilityMeasure X) : observationLaw (U : Measure X) measurable_id = U :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id
  have hLaw : Tendsto (fun n ↦ observationLaw (μ n) measurable_id) atTop
      (𝓝 (observationLaw ν measurable_id)) := by
    simpa only [μ, ν, hId] using h
  obtain ⟨κ, hTarget, hSources, hAlmost⟩ :=
    exists_fullSequenceObservationCoupling_of_pseudometrizable μ ν
      (fun _ ↦ id) (fun _ ↦ measurable_id) id measurable_id hLaw
  let Ω := (X × ℝ) × (ℕ → X)
  let τ (p : Ω) := p.1.1
  let π (n : ℕ) (p : Ω) := p.2 n
  have hτ : MeasurePreserving τ κ ν := ⟨measurable_fst.comp measurable_fst, hTarget⟩
  have hπ (n : ℕ) : MeasurePreserving (π n) κ (μ n) :=
    ⟨(measurable_pi_apply n).comp measurable_snd, hSources n⟩
  have : IsProbabilityMeasure κ :=
    (Measure.isProbabilityMeasure_map_iff hτ.aemeasurable).mp (hτ.map_eq.symm ▸ inferInstance)
  have hConverges : ∀ᵐ p ∂κ, Tendsto (fun n ↦ H n (π n p)) atTop (𝓝 (G (τ p))) := by
    filter_upwards [hAlmost, hτ.quasiMeasurePreserving.ae hCont] with p hp hc
    exact hc _ hp
  have hRead := tendsto_observationLaw_of_ae_tendsto κ
    (fun n ↦ (hH n).comp (hπ n).measurable) (hG.comp hτ.measurable) hConverges
  have hMove {U : Measure Ω} [IsProbabilityMeasure U] {V : ProbabilityMeasure X}
      {f : Ω → X} (hf : MeasurePreserving f U (V : Measure X)) {g : X → Y} (hg : Measurable g) :
      observationLaw U (hg.comp hf.measurable) = V.map g := by
    apply ProbabilityMeasure.toMeasure_injective
    change Measure.map (g ∘ f) U = Measure.map g (V : Measure X)
    rw [← Measure.map_map hg hf.measurable, hf.map_eq]
  rw [hMove hτ hG] at hRead
  exact hRead.congr (fun n ↦ hMove (hπ n) (hH n))

end NHBandPoisson
