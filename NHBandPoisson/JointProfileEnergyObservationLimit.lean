module

public import NHBandPoisson.ProfileEnergyObservationLimit

/-! Tight continuous proxies allow integrated discrepancy limits
jointly with any accompanying statistic. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 8500000 in
theorem tendsto_jointProfileEnergyLaw_of_tight_path_approximation {Ω J A : Type*}
    [MeasurableSpace Ω] [Fintype J] [MetricSpace A] [MeasurableSpace A] [BorelSpace A]
    [SecondCountableTopology A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Ω → J → unitInterval → unitInterval) (hF : ∀ n p j, Monotone (F n p j))
    (r : ℕ → Ω → J → ℝ) (hR : ∀ n j, Measurable (fun p ↦ r n p j))
    (hM : ∀ n j m i, Measurable (fun p ↦ F n p j (unitDyadicGrid m i)))
    (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    (Z : ℕ → Ω → A) (hZ : ∀ n, Measurable (Z n))
    (hApprox : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε)
    {Q : ProbabilityMeasure (A × (J → C(unitInterval, ℝ)))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk (hG n))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk (Measurable.of_eval fun j ↦
      measurable_unitIntervalProfileEnergy (hR n j) (fun p ↦ hF n p j) (hM n j)))) atTop
      (𝓝 (Q.map (fun x ↦ (x.1,fun j ↦ unitIntervalPathEnergy (x.2 j))))) := by
  let T (f : J → C(unitInterval, ℝ)) (j : J) := unitIntervalPathEnergy (f j)
  let U (p : A × (J → C(unitInterval, ℝ))) := (p.1,T p.2)
  let X (n : ℕ) (p : Ω) := (Z n p,T (G n p))
  let Y (n : ℕ) (p : Ω) := (Z n p,fun j ↦ unitIntervalProfileEnergy (r n p j) (F n p j))
  have hT : Continuous T := continuous_pi fun j ↦ continuous_unitIntervalPathEnergy.comp (continuous_apply j)
  have hU : Continuous U := continuous_fst.prodMk (hT.comp continuous_snd)
  have hX n : Measurable (X n) := hU.measurable.comp ((hZ n).prodMk (hG n))
  have hY n : Measurable (Y n) := (hZ n).prodMk (Measurable.of_eval fun j ↦
    measurable_unitIntervalProfileEnergy (hR n j) (fun p ↦ hF n p j) (hM n j))
  have hXLaw : Tendsto (fun n ↦ observationLaw μ (hX n)) atTop (𝓝 (Q.map U)) := by
    refine ((ProbabilityMeasure.continuous_map hU).continuousAt.tendsto.comp hLaw).congr
      fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (fun p ↦ (Z n p,G n p))).map U = μ.map (X n)
    rw [Measure.map_map hU.measurable ((hZ n).prodMk (hG n))]
    rfl
  have hGLaw : Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 (Q.map Prod.snd)) := by
    refine ((ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp hLaw).congr
      fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (fun p ↦ (Z n p,G n p))).map Prod.snd = μ.map (G n)
    rw [Measure.map_map measurable_snd ((hZ n).prodMk (hG n))]
    rfl
  refine tendsto_observationLaw_of_dist_tendsto_zero (fun _ : ℕ ↦ μ) hX hY hXLaw ?_
  intro ε hε
  have h := tendsto_measureReal_profileEnergy_approximation_dist μ F hF r hR hM G hG hApprox hGLaw ε hε
  refine h.congr fun n ↦ ?_
  congr 1
  ext p
  change ε < _ ↔ ε < dist (X n p) (Y n p)
  rw [Prod.dist_eq]
  change ε < _ ↔ ε < max (dist (Z n p) (Z n p)) _
  rw [dist_self,max_eq_right dist_nonneg]

end NHBandPoisson
