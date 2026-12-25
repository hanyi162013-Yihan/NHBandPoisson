module

public import PoissonPathRatioTheorems
public import NHBandPoisson.PoissonPathRatios

/-! The good-set translation estimates in Section 4.1 imply (4.4)
for both signs and supply all the ratio inputs to Section 7. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem openNearMultipleHit_of_typical (h : PoissonRatioTypical)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) : OpenNearMultipleHit δ :=
  openNearMultipleHit_of_path_ratios (poissonOpenRatioDecay_of_typical h)
    (poissonOpenLocalInverseRatio_of_typical h) hδ hδ'

theorem poisson_estimates_of_typical
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (h : PoissonRatioTypical) (hd : PoissonNearColumnDecay) : PoissonColumnEstimates :=
  poisson_estimates_of_path_ratios hr hp (poissonOpenRatioDecay_of_typical h)
    (poissonOpenLocalInverseRatio_of_typical h) hd

theorem expanded_density_poisson_and_crossover_of_typical
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (h : PoissonRatioTypical) (hd : PoissonNearColumnDecay) :
    ExpandedTheorem1_2 ∧ PoissonFullRangeLaplace ∧
    ∀ τ : ℕ → ℝ, ∀ hτ : ∀ n, 0 < τ n, Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  expanded_density_poisson_and_crossover_of_path_ratios hr hp (poissonOpenRatioDecay_of_typical h)
    (poissonOpenLocalInverseRatio_of_typical h) hd

end NHBandPoisson

