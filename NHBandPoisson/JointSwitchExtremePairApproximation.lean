module

public import NHBandPoisson.SwitchExtremePairScaling
public import NHBandPoisson.JointObservationApproximation

/-! Uniform approximation of raw profiles preserves the signed
extrema jointly with a separate observation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric
open scoped Topology

namespace NHBandPoisson

theorem tendsto_jointDyadicExtremePairLaw_of_path_approximation
    {Ω A J : Type*} [MeasurableSpace Ω] [Fintype J]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℕ → Ω → A) (hZ : ∀ n, Measurable (Z n))
    (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    (g : ℕ → Ω → J → unitInterval → ℝ)
    (hg : ∀ n j m i, Measurable (fun p ↦ g n p j (unitDyadicGrid m i)))
    (hEnd : ∀ n p j, G n p j 1 = 0)
    (hApprox : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j t, |g n p j t-G n p j t| < ε)
    {Q : ProbabilityMeasure (A × (J → C(unitInterval, ℝ)))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk (hG n))) atTop (𝓝 Q)) :
    Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk
      (Measurable.of_eval fun j ↦ measurable_unitDyadicExtremePair (hg n j)))) atTop
      (𝓝 (Q.map (fun x ↦ (x.1,fun j ↦ unitIntervalExtremePair (x.2 j))))) := by
  let T (x : A × (J → C(unitInterval, ℝ))) := (x.1,fun j ↦ unitIntervalExtremePair (x.2 j))
  let X (n : ℕ) (p : Ω) := T (Z n p,G n p)
  let Y (n : ℕ) (p : Ω) := (Z n p,fun j ↦ unitDyadicExtremePair (g n p j))
  have hT : Continuous T := continuous_fst.prodMk (continuous_pi fun j ↦
    continuous_unitIntervalExtremePair.comp ((continuous_apply j).comp continuous_snd))
  have hX n : Measurable (X n) := hT.measurable.comp ((hZ n).prodMk (hG n))
  have hY n : Measurable (Y n) := (hZ n).prodMk
    (Measurable.of_eval fun j ↦ measurable_unitDyadicExtremePair (hg n j))
  have hXLaw : Tendsto (fun n ↦ observationLaw μ (hX n)) atTop (𝓝 (Q.map T)) := by
    refine ((ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp hLaw).congr
      fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (fun p ↦ (Z n p,G n p))).map T = μ.map (X n)
    rw [Measure.map_map hT.measurable ((hZ n).prodMk (hG n))]
    rfl
  refine tendsto_observationLaw_of_ae_eventually_dist_lt μ hX hY ?_ hXLaw
  filter_upwards [hApprox] with p hp
  intro ε hε
  filter_upwards [hp (ε/2) (half_pos hε)] with n hn
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [Prod.dist_eq,max_le_iff]
  refine ⟨by simp [X,Y,T,(half_pos hε).le],?_⟩
  apply (dist_pi_le_iff (half_pos hε).le).mpr
  intro j
  rw [dist_comm]
  exact dist_unitDyadicExtremePair_le (half_pos hε).le (hEnd n p j) (fun t ↦ (hn j t).le)

end NHBandPoisson
