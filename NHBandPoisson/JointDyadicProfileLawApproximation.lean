module

public import NHBandPoisson.DyadicProfileLawApproximation
public import NHBandPoisson.JointObservationApproximation

/-! Dyadic path interpolation preserves a joint limit with an
accompanying observation. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 4000000 in
theorem tendsto_jointDyadicProfilePathLaw_of_tight_path_approximation
    {Ω I J A : Type*} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    [MetricSpace A] [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (Z : ℕ → Ω → A) (hZ : ∀ n, Measurable (Z n))
    (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    {Q : ProbabilityMeasure (A × (J → C(unitInterval, ℝ)))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk (hG n))) atTop (𝓝 Q))
    (T : (J → C(unitInterval, ℝ)) → I → C(unitInterval, ℝ)) (hT : Continuous T)
    (D : ℕ → Ω → I → unitInterval → ℝ)
    (hD : ∀ n i t, Measurable (fun p ↦ D n p i t))
    (hApprox : ∀ K : Set (J → C(unitInterval, ℝ)), IsCompact K → ∀ ε > (0:ℝ),
      ∀ᵐ p ∂μ, ∀ᶠ n in atTop, G n p ∈ K → ∀ i t, |D n p i t-T (G n p) i t| ≤ ε) :
    let Y (n : ℕ) (p : Ω) (i : I) := unitDyadicLinearInterpolant (m n) (D n p i)
    let hY (n : ℕ) : Measurable (Y n) :=
      Measurable.of_eval fun i ↦ measurable_unitDyadicLinearInterpolant (m n) (hD n i)
    Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk (hY n))) atTop
      (𝓝 (Q.map (fun x ↦ (x.1,T x.2)))) := by
  intro Y hY
  let X (n : ℕ) := T ∘ G n
  let U (x : A × (J → C(unitInterval, ℝ))) := (x.1,T x.2)
  have hX n : Measurable (X n) := hT.measurable.comp (hG n)
  have hU : Continuous U := continuous_fst.prodMk (hT.comp continuous_snd)
  have hXLaw : Tendsto (fun n ↦ observationLaw μ ((hZ n).prodMk (hX n))) atTop (𝓝 (Q.map U)) := by
    refine ((ProbabilityMeasure.continuous_map hU).continuousAt.tendsto.comp hLaw).congr
      fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (μ.map (fun p ↦ (Z n p,G n p))).map U = μ.map (fun p ↦ (Z n p,X n p))
    rw [Measure.map_map hU.measurable ((hZ n).prodMk (hG n))]
    rfl
  exact tendsto_jointObservationLaw_of_dist_tendsto_zero μ hZ hX hY hXLaw
    (tendsto_measureReal_dyadicProfilePath_approximation_dist μ m hm G hG
      (tendsto_observationLaw_snd_of_joint μ hZ hG hLaw) T hT D hD hApprox)

end NHBandPoisson
