module

public import PoissonColumnReduction
public import NHBandPoisson.ColumnActiveComparison

/-! Expanded Theorem 1.2 and the route from the comparisons in Appendix C
to the full-range Poisson and crossover results. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

/-- Definition (1.1), positivity and the qualitative density limit in
Theorem 1.2 already follow from the earlier version of the proof. -/
theorem expanded_density_qualitative :
    IsBulkMeanDensity bulkMeanDensityLimit ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) ∧
      TendstoUniformlyOn bulkMeanDensityLimit (fun _ ↦ Real.pi⁻¹) atTop (bulk δ) :=
  ⟨isBulkMeanDensity_bulkMeanDensityLimit, fun _ hδ hδ' ↦
    ⟨exists_bulkMeanDensityLimit_lower hδ hδ',
      tendstoUniformlyOn_bulkDensity_of_growingWidthRate growingWidthBulkDensityRate hδ hδ'⟩⟩

def ExpandedTheorem1_2 : Prop :=
  IsBulkMeanDensity bulkMeanDensityLimit ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 →
      (∃ c > 0, ∀ W : ℕ, 1 ≤ W → ∀ z ∈ bulk δ, c ≤ bulkMeanDensityLimit W z) ∧
      TendstoUniformlyOn bulkMeanDensityLimit (fun _ ↦ Real.pi⁻¹) atTop (bulk δ)) ∧
    ExpandedBulkDensityRate bulkMeanDensityLimit

/-- The quantitative clause needs only the short-ring column comparison. -/
theorem expanded_theorem1_2_of_ring_comparison (h : RingColumnComparison) : ExpandedTheorem1_2 :=
  ⟨expanded_density_qualitative.1, expanded_density_qualitative.2, expandedBulkDensityRate_of_column h⟩

theorem poisson_estimates_of_active_column_comparisons
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hm : ∀ δ : ℝ, 0 < δ → δ < 1 → OpenNearMultipleHit δ)
    (hd : PoissonNearColumnDecay) (ht : PoissonOpenDerivativeTail) : PoissonColumnEstimates :=
  poisson_column_estimates_of_paper_inputs (poissonColumnOnePoint_ring_of_comparison hr)
    (poissonColumnOnePoint_open_of_active hp) hm hd ht

/-- Appendix C.7, Theorem 1.3 and the Poisson endpoint of Theorem 1.8.
The short-path comparison here involves only the active spectral column. -/
theorem expanded_density_poisson_and_crossover_of_comparisons
    (hr : RingColumnComparison) (hp : OpenActiveColumnComparison)
    (hm : ∀ δ : ℝ, 0 < δ → δ < 1 → OpenNearMultipleHit δ)
    (hd : PoissonNearColumnDecay) (ht : PoissonOpenDerivativeTail) :
    ExpandedTheorem1_2 ∧ PoissonFullRangeLaplace ∧
    ∀ τ : ℕ → ℝ, ∀ hτ : ∀ n, 0 < τ n, Tendsto τ atTop atTop →
      Tendsto (fun n ↦ crossoverCenterPointProcessLaw (hτ n)) atTop (𝓝 piInversePlanarPoissonLaw) :=
  ⟨expanded_theorem1_2_of_ring_comparison hr,
    poisson_laplace_and_crossover_of_paper_inputs (poissonColumnOnePoint_ring_of_comparison hr)
      (poissonColumnOnePoint_open_of_active hp) hm hd ht⟩

end NHBandPoisson
