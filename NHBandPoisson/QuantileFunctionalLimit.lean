module

public import NHBandPoisson.QuantileObservationLimit
public import NHBandPoisson.DyadicProfileLawApproximation

/-! Quantile discrepancies interpolated on any refining dyadic mesh
have a functional limit in the uniform topology. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

set_option maxHeartbeats 9000000 in
theorem tendsto_dyadicQuantilePathLaw_of_tight_path_approximation
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop)
    (F : ℕ → Ω → J → unitInterval → unitInterval) (hF : ∀ n p j, Monotone (F n p j))
    (r : ℕ → Ω → J → ℝ) (G : ℕ → Ω → J → C(unitInterval, ℝ)) (hG : ∀ n, Measurable (G n))
    (hEnd : ∀ n p j, G n p j 0 = 0 ∧ G n p j 1 = 0)
    (hRate : ∀ᵐ p ∂μ, ∀ j, Tendsto (fun n ↦ r n p j) atTop atTop)
    (hApprox : ∀ᵐ p ∂μ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ j u,
      |r n p j*((F n p j u:ℝ)-(u:ℝ))-G n p j u| < ε)
    (hY : ∀ n j t, Measurable (fun p ↦
      r n p j*((unitIntervalGeneralizedInverse (F n p j) t:ℝ)-(t:ℝ))))
    {Q : ProbabilityMeasure (J → C(unitInterval, ℝ))}
    (hLaw : Tendsto (fun n ↦ observationLaw μ (hG n)) atTop (𝓝 Q)) :
    let Y (n : ℕ) (p : Ω) (j : J) := unitDyadicLinearInterpolant (m n) (fun t ↦
      r n p j*((unitIntervalGeneralizedInverse (F n p j) t:ℝ)-(t:ℝ)))
    let hY' (n : ℕ) : Measurable (Y n) :=
      Measurable.of_eval fun j ↦ measurable_unitDyadicLinearInterpolant (m n) (hY n j)
    Tendsto (fun n ↦ observationLaw μ (hY' n)) atTop (𝓝 (Q.map (fun f ↦ -f))) := by
  intro Y hY'
  apply tendsto_dyadicProfilePathLaw_of_tight_path_approximation μ m hm G hG hLaw
    (fun f ↦ -f) continuous_neg (fun n p j t ↦
      r n p j*((unitIntervalGeneralizedInverse (F n p j) t:ℝ)-(t:ℝ))) hY
  intro K hK ε hε
  refine (ae_eventually_uniform_quantileDiscrepancy_add_le_on_compact μ
    id F hF r G hEnd hRate hApprox hK hε).mono fun p hp ↦ hp.mono fun n hn hk j t ↦ ?_
  change |r n p j*((unitIntervalGeneralizedInverse (F n p j) t:ℝ)-(t:ℝ))-(-G n p j t)| ≤ ε
  rw [sub_neg_eq_add]
  exact hn hk j t

end NHBandPoisson
