module

public import ExpandedPartitionPoisson
public import ExpandedBorelLaplaceTransfer

/-! Section 7.3. Uniform Laplace convergence at unit unfolded scale
for every nonnegative Borel test with bounded support. No bound on
its height is required. One choice of the partition works throughout. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

/-- Both the direct sum of the ordinary paths and the original ring
have the Borel Laplace limit, uniformly in the center. -/
theorem expanded_partition_borel_laplace_both {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} (hw : ∀ n, 1 ≤ W n) (hl : ∀ n, 1 ≤ L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    ∃ P : ∀ n, OpenPathPartition (L n),
      (∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n)) ∧
      ∀ f : ℂ → ℝ, Measurable f → Bornology.IsBounded (Function.support f) →
        (∀ w, 0 ≤ f w) →
      TendstoUniformlyOn (fun n v ↦
        let t := Real.sqrt (((W n * L n : ℕ) : ℝ) * bulkMeanDensityLimit (W n) v)
        ∫ A : BandMatrix (W n) (L n),
          Real.exp (-(∑ j, f ((P n).unfoldedRingLeafEigenvalues t v A j)))
          ∂matrixLaw (W n) (L n)) (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ) ∧
      TendstoUniformlyOn (fun n v ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) v f)
        (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ) := by
  obtain ⟨P,hP,H⟩ := expanded_partition_laplace_both hδ hδ' hw hl h
  have ha := tendsto_poissonAspectRoot hw hl h
  have hm (R : ℝ) (hR : 0 < R) := expanded_partition_density_counts_unfolded (L:=L)
    hδ hδ' hR.le zero_lt_one (Eventually.of_forall hw) (tendsto_expandedPartitionBlocks_div hw ha)
  refine ⟨P,hP,?_⟩
  intro f hf hb hf₀
  have hc : HasCompactSupport f := hb.isCompact_closure
  let μ n := matrixLaw (W n) (L n)
  constructor
  · apply ExpandedBorelLaplace.uniform_of_moving hδ'
    intro z hz
    let Y (n : ℕ) := ((P n).unfoldedRingLeafEigenvalues (poissonCutScale W L z n) (z n) :
      BandMatrix (W n) (L n) → (P n).LeafEigenvalue (W n) → ℂ)
    exact ExpandedBorelLaplace.tendsto_of_counts μ Y
      (fun n ↦ (P n).measurable_unfoldedRingLeafEigenvalues _ _)
      (fun R hR ↦ by
        filter_upwards [hP,hm R hR] with n hp hn U hU hu
        exact (hn (P n) hp.min _ (hz n) U hU hu).2)
      (fun g hg hgc hg₀ ↦ ((H z hz).2 g hg hgc hg₀).1) hf hc hf₀
  · apply ExpandedBorelLaplace.uniform_of_moving hδ'
    intro z hz
    let X (n : ℕ) (A : BandMatrix (W n) (L n)) :=
      fun j ↦ (poissonCutScale W L z n:ℂ) * (orderedEigenvalues A j - z n)
    exact ExpandedBorelLaplace.tendsto_of_counts μ X
      (fun n ↦ measurable_unfoldedRingEigenvalues _ _)
      (fun R hR ↦ by
        filter_upwards [hP,hm R hR] with n hp hn U hU hu
        have hX := (hn (P n) hp.min _ (hz n) U hU hu).1
        simp_rw [scaledBandWindowCount_cast_eq_sum] at hX
        exact hX)
      (fun g hg hgc hg₀ ↦ ((H z hz).2 g hg hgc hg₀).2) hf hc hf₀

/-- Theorem 1.3 for nonnegative measurable tests of bounded support,
without any regularity assumption on the boundary of their supports. -/
theorem expanded_partition_uniform_borel_laplace :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∀ W L : ℕ → ℕ,
    (∀ n, 1 ≤ W n) → (∀ n, 1 ≤ L n) →
    Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0) →
    ∀ f : ℂ → ℝ, Measurable f → Bornology.IsBounded (Function.support f) → (∀ w, 0 ≤ f w) →
      TendstoUniformlyOn (fun n v ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) v f)
        (fun _ ↦ unitPlanarPoissonLaplace f) atTop (bulk δ) := by
  intro δ hδ hδ' W L hw hl h f hf hb hf₀
  obtain ⟨_,_,hP⟩ := expanded_partition_borel_laplace_both hδ hδ' hw hl h
  exact (hP f hf hb hf₀).2

end NHBandPoisson
