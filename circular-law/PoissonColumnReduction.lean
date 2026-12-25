module

public import PoissonColumnTheorems
public import NHBandPoisson.PoissonMarkTransfer

/-! Inputs stated in the notation of the expanded paper. In particular
the good-mark estimate of Step 5 follows from the derivative tail in
Lemma 7.1 and the previously proved inverse-mark moment bound. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

theorem poisson_column_bad_marks (h : PoissonOpenDerivativeTail) : PoissonNearBadMarks :=
  poissonNearBadMarks_of_derivative_tail
    (fun _ hδ hδ' ↦ exists_bulkMeanDensityLimit_lower hδ hδ') h

theorem poisson_column_estimates_of_paper_inputs
    (hRing : PoissonColumnOnePoint finiteRingDensity)
    (hPath : PoissonColumnOnePoint finiteOpenDensity)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hDecay : PoissonNearColumnDecay)
    (hTail : PoissonOpenDerivativeTail) : PoissonColumnEstimates :=
  ⟨hRing,hPath,hMultiple,hDecay,poisson_column_bad_marks hTail⟩

/-- Theorem 1.3 and the vague limit in Theorem 1.8(c), conditional on
Proposition C.1, Lemma 6.2(i), (6.4) and the derivative tail in (7.3). -/
theorem poisson_laplace_and_crossover_of_paper_inputs
    (hRing : PoissonColumnOnePoint finiteRingDensity)
    (hPath : PoissonColumnOnePoint finiteOpenDensity)
    (hMultiple : ∀ δ : ℝ,0<δ → δ<1 → OpenNearMultipleHit δ)
    (hDecay : PoissonNearColumnDecay)
    (hTail : PoissonOpenDerivativeTail) :
    PoissonFullRangeLaplace ∧
    ∀ τ : ℕ→ℝ,∀ hτ : ∀ n,0<τ n,Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) := by
  have H := poisson_column_estimates_of_paper_inputs hRing hPath hMultiple hDecay hTail
  exact ⟨poisson_column_laplace H,poisson_column_crossover_endpoint H⟩

end NHBandPoisson
