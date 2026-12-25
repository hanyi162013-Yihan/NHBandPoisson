module

public import PoissonLemmaSeven
public import NHBandPoisson.PoissonDerivativeMean

/-! The first inequality in Lemma 7.1 follows from the ordinary
deleted-row estimate (4.4). Only the second derivative test remains here. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem openNearMultipleHit_of_ratio_and_tail (hm : PoissonOpenRatioDecay)
    (ht : PoissonOpenDerivativeTail) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    OpenNearMultipleHit δ :=
  openNearMultipleHit_of_moments poissonOpenShiftBound (poissonOpenDerivativeMean_of_ratio_decay hm) ht hδ hδ'

theorem poisson_estimates_of_ratio_and_tail
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hm : PoissonOpenRatioDecay)
    (hd : PoissonNearColumnDecay) (ht : PoissonOpenDerivativeTail) : PoissonColumnEstimates :=
  poisson_estimates_of_log_bound hr hp (poissonProbeLogBound_of_moments poissonOpenShiftBound (poissonOpenDerivativeMean_of_ratio_decay hm)) hd ht

/-- Appendix C.7, Theorem 1.3 and the Poisson endpoint of Theorem 1.8.
The short-path comparison here involves only the active spectral column. -/
theorem expanded_density_poisson_and_crossover_of_ratio_and_tail
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hm : PoissonOpenRatioDecay)
    (hd : PoissonNearColumnDecay) (ht : PoissonOpenDerivativeTail) :
    ExpandedTheorem1_2 ∧ PoissonFullRangeLaplace ∧
    ∀ τ : ℕ → ℝ, ∀ hτ : ∀ n, 0 < τ n, Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  expanded_density_poisson_and_crossover_of_log_bound hr hp
    (poissonProbeLogBound_of_moments poissonOpenShiftBound (poissonOpenDerivativeMean_of_ratio_decay hm)) hd ht

end NHBandPoisson
