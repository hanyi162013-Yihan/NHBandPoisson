module

public import NHBandPoisson.DiscreteObservationMismatch
public import NHBandPoisson.SphericalMaximumGumbel

/-! Almost-sure closeness on a coupling transfers weak convergence. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_observationLaw_of_ae_eventually_dist_lt {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F G : ℕ → Ω → X}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n))
    (hClose : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, dist (F n p) (G n p) < ε)
    {Q : ProbabilityMeasure X}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hF n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 Q) := by
  refine tendsto_observationLaw_of_dist_tendsto_zero (fun _ : ℕ ↦ μ) hF hG hLaw ?_
  intro ε hε
  apply tendsto_measureReal_zero_of_ae_eventually_notMem μ
    (fun n ↦ measurableSet_lt measurable_const ((hF n).dist (hG n)))
  filter_upwards [hClose] with p hp
  filter_upwards [hp ε hε] with n hn
  exact not_lt_of_ge hn.le

theorem tendsto_observationLaw_prod_of_ae_tendsto_const {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
    [MeasurableSpace Y] [PseudoMetricSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {F : ℕ → Ω → X} {G : ℕ → Ω → Y}
    (hF : ∀ n, Measurable (F n)) (hG : ∀ n, Measurable (G n)) {c : Y}
    (hT : ∀ᵐ p ∂μ, Tendsto (fun n ↦ G n p) atTop (𝓝 c))
    {Q : ProbabilityMeasure X}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hF n)) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ ((hF n).prodMk (hG n))) atTop (𝓝 (Q.map (fun x ↦ (x,c)))) := by
  let B (x : X) := (x,c)
  have hB : Continuous B := continuous_id.prodMk continuous_const
  have hRef : Tendsto (fun n ↦ observationLaw μ ((hF n).prodMk (measurable_const (a:=c)))) atTop
      (𝓝 (Q.map B)) := by
    have h := (ProbabilityMeasure.continuous_map hB).continuousAt.tendsto.comp hLaw
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (F n)).map B = μ.map (fun p ↦ (F n p,c))
    rw [Measure.map_map hB.measurable (hF n)]
    rfl
  refine tendsto_observationLaw_of_ae_eventually_dist_lt μ
    (fun n ↦ (hF n).prodMk measurable_const) (fun n ↦ (hF n).prodMk (hG n)) ?_ hRef
  filter_upwards [hT] with p hp
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hp ε hε] with n hn
  change dist (F n p,c) (F n p,G n p) < ε
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_comm c]
  exact hn

end NHBandPoisson
