module

public import PoissonRatioTheorems
public import NHBandPoisson.PoissonDerivativeTail

/-! Section 7 of BandColumn_expanded. The ordinary deleted-row ratios
give both derivative estimates and the resulting short-path multiple-hit
bound. The density comparisons and the core estimate are separate inputs. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem openNearMultipleHit_of_path_ratios (hm : PoissonOpenRatioDecay)
    (hl : PoissonOpenLocalInverseRatio) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    OpenNearMultipleHit δ :=
  openNearMultipleHit_of_ratio_and_tail hm (poissonOpenDerivativeTail_of_ratios hm hl) hδ hδ'

theorem poisson_estimates_of_path_ratios
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hm : PoissonOpenRatioDecay) (hl : PoissonOpenLocalInverseRatio)
    (hd : PoissonNearColumnDecay) : PoissonColumnEstimates :=
  poisson_estimates_of_ratio_and_tail hr hp hm hd (poissonOpenDerivativeTail_of_ratios hm hl)

/-- The density rate, full Poisson range and infinite-time endpoint
from two spectral comparisons, two ordinary ratio estimates and (6.4). -/
theorem expanded_density_poisson_and_crossover_of_path_ratios
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hm : PoissonOpenRatioDecay) (hl : PoissonOpenLocalInverseRatio)
    (hd : PoissonNearColumnDecay) :
    ExpandedTheorem1_2 ∧ PoissonFullRangeLaplace ∧
    ∀ τ : ℕ → ℝ, ∀ hτ : ∀ n, 0 < τ n, Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  expanded_density_poisson_and_crossover_of_ratio_and_tail hr hp hm hd
    (poissonOpenDerivativeTail_of_ratios hm hl)

end NHBandPoisson

