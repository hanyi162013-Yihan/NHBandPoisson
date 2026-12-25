module

public import NHBandPoisson.ObservationPairWithConstantLimit

/-! A continuous transformation with a concentrating second input
preserves a weak observation law when it is the identity at the limit. -/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped Topology

namespace NHBandPoisson

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 2300000 in
theorem tendsto_continuousObservation_of_concentrating_second
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Y Z : Type*}
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    [TopologicalSpace Z] [PseudoMetrizableSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {F : ∀ n, Ω n → Y} (hF : ∀ n, Measurable (F n))
    {D : ∀ n, Ω n → Z} (hD : ∀ n, Measurable (D n))
    (c : Z) {Q : ProbabilityMeasure Y}
    (hWeak : Tendsto (fun n ↦ observationLaw (μ n) (hF n)) atTop (𝓝 Q))
    (hClose : ∀ V ∈ 𝓝 c, Tendsto (fun n ↦ (μ n).real {x | D n x ∉ V}) atTop (𝓝 0))
    {T : Y × Z → Y} (hT : Continuous T) (hId : ∀ y, T (y, c) = y) :
    Tendsto (fun n ↦ observationLaw (μ n) (hT.measurable.comp ((hF n).prodMk (hD n)))) atTop (𝓝 Q) := by
  let : PseudoMetricSpace Y := pseudoMetrizableSpacePseudoMetric _
  let : PseudoMetricSpace Z := pseudoMetrizableSpacePseudoMetric _
  have hFar ε (hε : 0 < ε) : Tendsto (fun n ↦ (μ n).real {x | ε < dist (D n x) c}) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hClose (Metric.ball c ε) (Metric.ball_mem_nhds _ hε))
    exact Eventually.of_forall fun n ↦ measureReal_mono fun x hx hBall ↦
      (not_lt_of_ge (le_of_lt (show ε < dist (D n x) c from hx))) hBall
  let J (y : Y) := (y, c)
  have hJ : Measurable J := measurable_id.prodMk measurable_const
  have hJoint : Tendsto (fun n ↦ observationLaw (μ n) ((hF n).prodMk (hD n))) atTop (𝓝 (Q.map J)) :=
    tendsto_pairObservationLaw_of_constant_second μ hF hD Q c hWeak hFar
  have hLift : Continuous (fun Q' : ProbabilityMeasure (Y × Z) ↦ Q'.map T) := ProbabilityMeasure.continuous_map hT
  have h := hLift.continuousAt.tendsto.comp hJoint
  change Tendsto (fun n ↦ (observationLaw (μ n) ((hF n).prodMk (hD n))).map T) atTop (𝓝 ((Q.map J).map T)) at h
  have hEnd : (Q.map J).map T = Q := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((Q : Measure Y).map J).map T = (Q : Measure Y)
    rw [Measure.map_map hT.measurable hJ, show T ∘ J = id from funext hId, Measure.map_id]
  rw [hEnd] at h
  have hMap n : (observationLaw (μ n) ((hF n).prodMk (hD n))).map T =
      observationLaw (μ n) (hT.measurable.comp ((hF n).prodMk (hD n))) :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_map hT.measurable ((hF n).prodMk (hD n)))
  exact h.congr hMap

end NHBandPoisson
