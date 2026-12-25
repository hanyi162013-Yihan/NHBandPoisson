module

public import ExpandedMovingLaplaceTransfer
public import ExpandedMovingProcess

/-! Section 7.3 at the physical scale √N. Whenever the local mean
density along the moving centers tends to p > 0, all nonnegative
Borel tests with bounded support have the intensity-p Laplace limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

/-- No convergence of the centers or separate limit of the bandwidth
is needed. Test heights may be unbounded. -/
theorem expanded_moving_laplace {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n)
    (h : Tendsto (fun n ↦ (W n:ℝ) / Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    {z : ℕ → ℂ} (hz : ∀ n, z n ∈ bulk δ)
    (p : Ioi (0:ℝ)) (hp : Tendsto (fun n ↦ bulkMeanDensityLimit (W n) (z n)) atTop (𝓝 (p:ℝ)))
    {f : ℂ → ℝ} (hf : Measurable f) (hb : Bornology.IsBounded (Function.support f))
    (hf₀ : ∀ w, 0 ≤ f w) :
    Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
      Real.exp (-(∑ j, f ((Real.sqrt ((W n*L n:ℕ):ℝ):ℂ) * (orderedEigenvalues A j - z n))))
        ∂matrixLaw (W n) (L n)) atTop
      (𝓝 (Real.exp (-((p:ℝ) * ∫ w : ℂ, 1 - Real.exp (-f w))))) := by
  have hWeak := (expanded_moving_process_means hδ hδ' hW hL h hz p hp).1
  refine ExpandedBorelLaplace.tendsto_at_intensity (fun n ↦ matrixLaw (W n) (L n))
    (fun n ↦ Real.sqrt ((W n*L n:ℕ):ℝ)) z p hWeak ?_ hf hb hf₀
  intro R hR
  obtain ⟨P,hP⟩ := exists_expandedPartition hW hL h
  have hhalf : 0 < (p:ℝ)/2 := half_pos p.property
  have hD := expanded_partition_density_counts_eventually (L:=L) hδ hδ' hR.le hhalf
    (Eventually.of_forall hW) (tendsto_expandedPartitionBlocks_div hW (tendsto_poissonAspectRoot hW hL h))
  filter_upwards [hP,hD,Metric.tendsto_nhds.mp hp _ hhalf] with n hn hd hv U hU hs
  have h₁ := (hd (P n) hn.min _ (hz n) U hU hs).1
  rw [Real.dist_eq] at hv
  have h₂ : |bulkMeanDensityLimit (W n) (z n) * volume.real U - (p:ℝ) * volume.real U| ≤
      (p:ℝ)/2 * volume.real U := by
    rw [← sub_mul,abs_mul,abs_of_nonneg measureReal_nonneg]
    exact mul_le_mul_of_nonneg_right hv.le measureReal_nonneg
  refine (abs_sub_le _ (bulkMeanDensityLimit (W n) (z n) * volume.real U) _).trans ?_
  exact (add_le_add h₁ h₂).trans_eq (by rw [← add_mul,add_halves])

end NHBandPoisson
