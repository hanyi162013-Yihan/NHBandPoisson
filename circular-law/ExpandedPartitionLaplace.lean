module

public import ExpandedPartitionHits
public import NHBandPoisson.ExpandedPartitionMarks
public import NHBandPoisson.ExpandedPartitionLaplaceProduct

/-! Section 7.3, Step 4. The direct sum of the paths in the common
partition converges to unit planar Poisson statistics at every moving
bulk center. An expected count comparison on disks suffices to transfer
the resulting Laplace limit to the original ring. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {δ : ℝ} {W L : ℕ → ℕ} {z : ℕ → ℂ}

theorem expanded_partition_laplace_Y (hδ : 0<δ) (hδ' : δ<1)
    (P : ∀ n, OpenPathPartition (L n))
    (hZ : ∀ n, z n ∈ bulk δ) (hW : ∀ n, 1≤W n) (hL : ∀ n, 1≤L n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n)) :
    ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0≤f w) →
      Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
        Real.exp (-(∑ j, f ((P n).unfoldedRingLeafEigenvalues (poissonCutScale W L z n) (z n) A j)))
        ∂matrixLaw (W n) (L n)) atTop (𝓝 (unitPlanarPoissonLaplace f)) := by
  obtain ⟨c,hc,hs,ht,hl⟩ := expanded_partition_cut_scale hδ hδ' W L z hW hL hZ hb
  exact expanded_partition_laplace_product hδ hδ' P hZ hW hs hb hP fun _ hR ↦
    expanded_partition_disk_moments hδ hδ' hc P hZ hs ht hl hW hL hb hP hR

theorem expanded_partition_laplace_X (hδ : 0<δ) (hδ' : δ<1)
    (P : ∀ n, OpenPathPartition (L n))
    (hZ : ∀ n, z n ∈ bulk δ) (hW : ∀ n, 1≤W n) (hL : ∀ n, 1≤L n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    (hDiff : ExpandedPartitionDiskDifference W L z P) :
    ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → (∀ w, 0≤f w) →
      Tendsto (fun n ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) (z n) f)
        atTop (𝓝 (unitPlanarPoissonLaplace f)) :=
  fun f hf hc h₀ ↦ expanded_partition_laplace_transfer hδ hδ' P hZ hW hb hP hDiff f hf hc h₀
    (expanded_partition_laplace_Y hδ hδ' P hZ hW hL hb hP f hf hc h₀)

end NHBandPoisson
