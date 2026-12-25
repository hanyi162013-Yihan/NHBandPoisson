module

public import ColumnDensityTheorems
public import NHBandPoisson.PoissonProbeTransfer

/-! Section 7.2. The path multiple-hit estimate suffices in its derivative form. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem poisson_estimates_of_derivative_bounds
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hs : PoissonProbeSupTail)
    (hd : PoissonNearColumnDecay) (ht : PoissonOpenDerivativeTail) : PoissonColumnEstimates :=
  poisson_column_estimates_of_paper_inputs (poissonColumnOnePoint_ring_of_comparison hr)
    (poissonColumnOnePoint_open_of_active hp)
      (fun _ hδ hδ' ↦ openNearMultipleHit_of_derivative_bounds hs ht hδ hδ') hd ht

/-- Appendix C.7, Theorem 1.3 and the Poisson endpoint of Theorem 1.8.
The short-path comparison here involves only the active spectral column. -/
theorem expanded_density_poisson_and_crossover_of_derivative_bounds
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hs : PoissonProbeSupTail)
    (hd : PoissonNearColumnDecay) (ht : PoissonOpenDerivativeTail) :
    ExpandedTheorem1_2 ∧ PoissonFullRangeLaplace ∧
    ∀ τ : ℕ → ℝ, ∀ hτ : ∀ n, 0 < τ n, Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  ⟨expanded_theorem1_2_of_ring_comparison hr,
    poisson_laplace_and_crossover_of_paper_inputs (poissonColumnOnePoint_ring_of_comparison hr)
      (poissonColumnOnePoint_open_of_active hp)
      (fun _ hδ hδ' ↦ openNearMultipleHit_of_derivative_bounds hs ht hδ hδ') hd ht⟩

end NHBandPoisson
