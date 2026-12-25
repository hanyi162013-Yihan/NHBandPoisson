module

public import PoissonTypicalTheorems
public import NHBandPoisson.PoissonRatioDirectional

/-! The full Poisson statement of BandColumn_expanded.
The tilted Gibbs mass estimate is now proved in Section 4.1.
The remaining ratio input concerns only deterministic directional bounds. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem openNearMultipleHit_of_directional (h : PoissonRatioDirectionalBounds)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) : OpenNearMultipleHit δ :=
  openNearMultipleHit_of_typical (poissonRatioTypical_of_directional h) hδ hδ'

theorem poisson_estimates_of_directional
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (h : PoissonRatioDirectionalBounds) (hd : PoissonNearColumnDecay) : PoissonColumnEstimates :=
  poisson_estimates_of_typical hr hp (poissonRatioTypical_of_directional h) hd

/-- Theorem 1.3 with both normalizations. No regularity in the width
sequence is assumed. Growth of W is used only for the second normalization. -/
theorem poisson_full_range_of_directional
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (h : PoissonRatioDirectionalBounds) (hd : PoissonNearColumnDecay)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (hb : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) :
    Tendsto (fun n ↦ ringSpectralPointProcessLaw bulkMeanDensityLimit (W n) (L n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W n) (L n)) (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n))
        atTop (𝓝 piInversePlanarPoissonLaw)) :=
  poisson_column_processes (poisson_estimates_of_directional hr hp h hd) hδ hδ' hW hL hb z hz

theorem expanded_density_poisson_and_crossover_of_directional
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (h : PoissonRatioDirectionalBounds) (hd : PoissonNearColumnDecay) :
    ExpandedTheorem1_2 ∧ PoissonFullRangeLaplace ∧
    ∀ τ : ℕ → ℝ, ∀ hτ : ∀ n, 0 < τ n, Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  expanded_density_poisson_and_crossover_of_typical hr hp (poissonRatioTypical_of_directional h) hd

end NHBandPoisson

