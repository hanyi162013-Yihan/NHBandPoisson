module

public import PoissonMomentTheorems
public import NHBandPoisson.PoissonOpenShift

/-! Section 7.2. The short-path multiple-hit estimate from the two parts of
Lemma 7.1. Appendix C.1 supplies the averaged exterior shift bound. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem openNearMultipleHit_of_lemma7_1 (hm : PoissonOpenDerivativeMean)
    (ht : PoissonOpenDerivativeTail) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    OpenNearMultipleHit δ :=
  openNearMultipleHit_of_moments poissonOpenShiftBound hm ht hδ hδ'

theorem poisson_estimates_of_lemma7_1
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hm : PoissonOpenDerivativeMean)
    (hd : PoissonNearColumnDecay) (ht : PoissonOpenDerivativeTail) : PoissonColumnEstimates :=
  poisson_estimates_of_log_bound hr hp (poissonProbeLogBound_of_moments poissonOpenShiftBound hm) hd ht

/-- Appendix C.7, Theorem 1.3 and the Poisson endpoint of Theorem 1.8.
The short-path comparison here involves only the active spectral column. -/
theorem expanded_density_poisson_and_crossover_of_lemma7_1
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hm : PoissonOpenDerivativeMean)
    (hd : PoissonNearColumnDecay) (ht : PoissonOpenDerivativeTail) :
    ExpandedTheorem1_2 ∧ PoissonFullRangeLaplace ∧
    ∀ τ : ℕ → ℝ, ∀ hτ : ∀ n, 0 < τ n, Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  expanded_density_poisson_and_crossover_of_log_bound hr hp
    (poissonProbeLogBound_of_moments poissonOpenShiftBound hm) hd ht

end NHBandPoisson
