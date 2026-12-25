module

public import PoissonDerivativeTheorems
public import NHBandPoisson.PoissonProbeLogTail

/-! Section 7.2. The logarithmic moment in Step 3 implies the upper derivative test. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem poisson_estimates_of_log_bound
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hs : PoissonProbeLogBound)
    (hd : PoissonNearColumnDecay) (ht : PoissonOpenDerivativeTail) : PoissonColumnEstimates :=
  poisson_estimates_of_derivative_bounds hr hp (poissonProbeSupTail_of_log hs) hd ht

/-- Appendix C.7, Theorem 1.3 and the Poisson endpoint of Theorem 1.8.
The short-path comparison here involves only the active spectral column. -/
theorem expanded_density_poisson_and_crossover_of_log_bound
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hs : PoissonProbeLogBound)
    (hd : PoissonNearColumnDecay) (ht : PoissonOpenDerivativeTail) :
    ExpandedTheorem1_2 ∧ PoissonFullRangeLaplace ∧
    ∀ τ : ℕ → ℝ, ∀ hτ : ∀ n, 0 < τ n, Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  expanded_density_poisson_and_crossover_of_derivative_bounds hr hp
    (poissonProbeSupTail_of_log hs) hd ht

end NHBandPoisson
