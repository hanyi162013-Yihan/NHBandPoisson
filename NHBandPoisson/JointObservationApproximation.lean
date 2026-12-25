module

public import NHBandPoisson.AlmostSureObservationLawComparison

/-! Replacing one coordinate by an approximation in probability
preserves a joint weak limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric
open scoped Topology

namespace NHBandPoisson

theorem tendsto_jointObservationLaw_of_dist_tendsto_zero {Ω A X : Type*}
    [MeasurableSpace Ω] [PseudoMetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : ℕ → Ω → A} {F G : ℕ → Ω → X}
    (hZ : ∀ n, Measurable (Z n)) (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    {Q : ProbabilityMeasure (A × X)}
    (hLaw : Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk (hF n))) atTop (𝓝 Q))
    (hClose : ∀ ε > (0:ℝ), Tendsto (fun n ↦ μ.real {p | ε < dist (F n p) (G n p)}) atTop (𝓝 0)) :
    Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk (hG n))) atTop (𝓝 Q) := by
  refine tendsto_observationLaw_of_dist_tendsto_zero (fun _ : ℕ ↦ μ)
    (fun n ↦ (hZ n).prodMk (hF n)) (fun n ↦ (hZ n).prodMk (hG n)) hLaw ?_
  intro ε hε
  refine (hClose ε hε).congr fun n ↦ ?_
  congr 1
  ext p
  change ε < dist (F n p) (G n p) ↔ ε < dist (Z n p,F n p) (Z n p,G n p)
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg]

theorem tendsto_observationLaw_snd_of_joint {Ω A X : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X] [TopologicalSpace A]
    [TopologicalSpace X] [BorelSpace A] [BorelSpace X]
    [SecondCountableTopology A] [SecondCountableTopology X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : ℕ → Ω → A} {F : ℕ → Ω → X}
    (hZ : ∀ n, Measurable (Z n)) (hF : ∀ n, Measurable (F n))
    {Q : ProbabilityMeasure (A × X)}
    (hLaw : Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk (hF n))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ (hF n)) atTop (𝓝 (Q.map Prod.snd)) := by
  refine ((ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hLaw).congr
    fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
  change (μ.map (fun p ↦ (Z n p,F n p))).map Prod.snd = μ.map (F n)
  rw [Measure.map_map measurable_snd ((hZ n).prodMk (hF n))]
  rfl

end NHBandPoisson
