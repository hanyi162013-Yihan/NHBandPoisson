module

public import PoissonPrefactorTheorems
public import NHBandPoisson.PoissonPrefactorBound
public import NHBandPoisson.RevisedCorePropagation

/-! Both estimates (4.4), Lemma 7.1, multiple hits in the near regime and
the bad-mark bound are unconditional. Theorem 1.3 is reduced to the two
one-point comparisons and the coupled resolvent-column estimate. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem poisson_open_multiple_hit {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) : OpenNearMultipleHit δ :=
  openNearMultipleHit_of_prefactor poisson_ratio_prefactor hδ hδ'

theorem poisson_near_bad_marks : PoissonNearBadMarks :=
  poissonNearBadMarks_of_derivative_tail
    (fun _ hδ hδ' ↦ exists_bulkMeanDensityLimit_lower hδ hδ') poisson_lemma7_1.2

theorem poisson_coupled_column_of_local (hDir : RevisedCoreDirectionEstimate)
    (hInt : RevisedCoreIntervalEstimate) : PoissonNearColumnDecay :=
  poissonNearColumnDecay_of_revisedCore_local poisson_path_ratios.1 hDir hInt

theorem poisson_estimates_of_three_columns
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hd : PoissonNearColumnDecay) : PoissonColumnEstimates :=
  ⟨poissonColumnOnePoint_ring_of_comparison hr,poissonColumnOnePoint_open_of_active hp,
    fun _ hδ hδ' ↦ poisson_open_multiple_hit hδ hδ',hd,poisson_near_bad_marks⟩

/-- Theorem 1.3 with both normalizations. No regularity in the width
sequence is assumed. Growth of W is used only for the second normalization. -/
theorem poisson_full_range_of_three_columns
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hd : PoissonNearColumnDecay)
    {δ : ℝ} (hδ : 0<δ) (hδ' : δ<1) {W L : ℕ→ℕ}
    (hW : ∀ n,1≤W n) (hL : ∀ n,1≤L n)
    (hb : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (z : ℕ→ℂ) (hz : ∀ n,z n∈bulk δ) :
    Tendsto (fun n ↦ ringSpectralPointProcessLaw bulkMeanDensityLimit (W n) (L n) (z n))
      atTop (𝓝 unitPlanarPoissonLaw) ∧
    (Tendsto W atTop atTop → Tendsto (fun n ↦ scaledBandSpectralPointProcessLaw
      (matrixLaw (W n) (L n)) (Real.sqrt ((W n*L n:ℕ):ℝ)) (z n))
        atTop (𝓝 piInversePlanarPoissonLaw)) :=
  poisson_column_processes (poisson_estimates_of_three_columns hr hp hd) hδ hδ' hW hL hb z hz

theorem expanded_density_poisson_and_crossover_of_three_columns
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hd : PoissonNearColumnDecay) :
    ExpandedTheorem1_2 ∧ PoissonFullRangeLaplace ∧
    ∀ τ : ℕ → ℝ, ∀ hτ : ∀ n, 0 < τ n, Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  expanded_density_poisson_and_crossover_of_prefactor hr hp poisson_ratio_prefactor hd

end NHBandPoisson


