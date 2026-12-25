module

public import NHBandPoisson.ExpandedPartitionLaplaceMoments

/-! Independent path product for Step 4 and the disk comparison used
to transfer it to the original ring. Both arguments use the same cut
and the same microscopic scale. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology

namespace NHBandPoisson

variable {δ : ℝ} {W L : ℕ → ℕ} {z : ℕ → ℂ}

/-- The direct sum Y. The sole remaining moment input is the pair of
vanishing sums for the chosen partition in Step 2. -/
theorem expanded_partition_laplace_product (hδ : 0<δ) (hδ' : δ<1)
    (P : ∀ n, OpenPathPartition (L n))
    (hZ : ∀ n, z n ∈ bulk δ) (hW : ∀ n, 1≤W n) (hs : ∀ n, 0 < poissonCutScale W L z n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    (hMom : ∀ R>0,
      Tendsto (fun n ↦ ∑ i : (P n).Leaf, expectedOpenUnfoldedDiskCount (W n)
        ((P n).leafLength i) (poissonCutScale W L z n) (z n) R ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∑ i : (P n).Leaf, expectedOpenDiskMultipleHit (W n)
        ((P n).leafLength i) (z n) (R/poissonCutScale W L z n)) atTop (𝓝 0))
    (f : ℂ → ℝ) (hf : Continuous f) (hfC : HasCompactSupport f) (hf₀ : ∀ w, 0≤f w) :
    Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
      Real.exp (-(∑ j, f ((P n).unfoldedRingLeafEigenvalues (poissonCutScale W L z n) (z n) A j)))
      ∂matrixLaw (W n) (L n)) atTop (𝓝 (unitPlanarPoissonLaplace f)) := by
  let s := poissonCutScale W L z
  let g (w : ℂ) := 1 - Real.exp (-f w)
  have hg : Continuous g := continuous_const.sub (Real.continuous_exp.comp hf.neg)
  have hg₀ (w : ℂ) : 0 ≤ g w := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf₀ w)))
  have hg₁ (w : ℂ) : g w ≤ 1 := sub_le_self _ (Real.exp_nonneg _)
  have hgC : HasCompactSupport g := by
    refine hfC.of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro w hw
    exact Function.mem_support.mpr fun h ↦ (Function.mem_support.mp hw) (by simp [g,h])
  have hMean := expanded_partition_linear_Y hδ hδ' P hZ hW hb hP hg hgC hg₀ hg₁
  let μ (n : ℕ) (i : (P n).Leaf) := openMatrixLaw (W n) ((P n).leafLength i)
  let a (n : ℕ) (i : (P n).Leaf) (A : BandMatrix (W n) ((P n).leafLength i)) :=
    fun j ↦ f ((s n:ℂ)*(orderedEigenvalues A j-z n))
  have ha (n : ℕ) (i : (P n).Leaf) : Measurable (a n i) := by
    refine measurable_pi_iff.mpr fun j ↦ ?_
    exact hf.measurable.comp (((measurable_orderedEigenvalues.eval (a:=j)).sub_const (z n)).const_mul _)
  have ha₀ (n : ℕ) (i : (P n).Leaf) (A : BandMatrix (W n) ((P n).leafLength i))
      (j : Fin (Fintype.card (Site (W n) ((P n).leafLength i)))) : 0 ≤ a n i A j := hf₀ _
  have hLinear : Tendsto (fun n ↦ ∑ i, expectedBoxLinearized (μ n) (a n) i) atTop
      (𝓝 (∫ w, g w)) := by
    refine hMean.congr fun n ↦ ?_
    exact ((P n).sum_expectedBoxLinearized_eq_integral_unfoldedRingLeafTest
      (s n) (z n) hf.measurable hf₀).symm
  obtain ⟨R,hR,hSupp⟩ := hfC.isBounded.subset_ball_lt 0 (0:ℂ)
  have hS (w : ℂ) (hw : f w ≠ 0) : ‖w‖ < R := by
    simpa only [mem_ball,dist_zero_right] using hSupp (subset_tsupport _ (Function.mem_support.mpr hw))
  obtain ⟨hSq,hMulti⟩ := hMom R hR
  have he (n : ℕ) (i : (P n).Leaf) :=
    (P n).expectedBoxLoss_and_multipleHit_le_disk (W:=W n) i (hs n) (z n) R hf.measurable hf₀ hS
  have hLoss : Tendsto (fun n ↦ ∑ i, expectedBoxLoss (μ n) (a n) i ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (fun n ↦
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (expectedBoxLoss_nonneg
        (μ n) (a n) i (ha₀ n i)) (he n i).1 2) hSq
  have hNonneg (n : ℕ) (i : (P n).Leaf) : 0 ≤ expectedBoxMultipleHit (μ n) (a n) i := by
    refine integral_nonneg fun A ↦ ?_
    change 0 ≤ poissonCellMultipleHit (a n i A)
    exact ite_nonneg (poissonCellHitCount_nonneg _) le_rfl
  have hHits : Tendsto (fun n ↦ ∑ i, expectedBoxMultipleHit (μ n) (a n) i) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ Finset.sum_nonneg fun i _ ↦ hNonneg n i)
      (fun n ↦ Finset.sum_le_sum fun i _ ↦ (he n i).2) hMulti
  have hprod := independentBoxLaplace_tendsto atTop μ a ha ha₀ (integral_nonneg hg₀)
    hLoss hHits hLinear
  exact hprod.congr fun n ↦ ((P n).integral_unfoldedRingLeafLaplace_eq_product
    (W:=W n) (s n) (z n) hf.measurable).symm

/-- The comparison required of Step 6 for a single moving center. -/
def ExpandedPartitionDiskDifference (W L : ℕ→ℕ) (z : ℕ→ℂ) (P : ∀ n, OpenPathPartition (L n)) : Prop :=
  let s := poissonCutScale W L z
  ∀ R>0, ∀ r>0, ∀ ε>0, ∀ᶠ n in atTop, ∀ u : ℂ, ‖u‖ ≤ R →
    (∫ A : BandMatrix (W n) (L n), |configurationDiskCount
      (fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)) u r -
      configurationDiskCount ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) u r|
        ∂matrixLaw (W n) (L n)) ≤ ε

theorem expanded_partition_laplace_transfer (hδ : 0<δ) (hδ' : δ<1)
    (P : ∀ n, OpenPathPartition (L n))
    (hZ : ∀ n, z n ∈ bulk δ) (hW : ∀ n, 1≤W n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    (hDiff : ExpandedPartitionDiskDifference W L z P)
    (f : ℂ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (hf₀ : ∀ w, 0≤f w)
    (hy : Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
      Real.exp (-(∑ j, f ((P n).unfoldedRingLeafEigenvalues (poissonCutScale W L z n) (z n) A j)))
      ∂matrixLaw (W n) (L n)) atTop (𝓝 (unitPlanarPoissonLaplace f))) :
    Tendsto (fun n ↦ ringSpectralLaplace bulkMeanDensityLimit (W n) (L n) (z n) f)
      atTop (𝓝 (unitPlanarPoissonLaplace f)) := by
  let μ n := matrixLaw (W n) (L n)
  let s := poissonCutScale W L z
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
  let Y (n : ℕ) (A : BandMatrix (W n) (L n)) := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
  have hX n : Measurable (X n) := measurable_unfoldedRingEigenvalues _ _
  have hY n : Measurable (Y n) := (P n).measurable_unfoldedRingLeafEigenvalues _ _
  have hMass := expanded_partition_disk_mass hδ hδ' P hZ hW hb hP
  have h := tendsto_abs_configurationFunction_sub_zero μ X Y hX hY hMass hDiff
    hf hc hf₀ (fun a ↦ Real.exp (-a)) (fun _ _ ha hb ↦ abs_exp_neg_sub_exp_neg_le ha hb)
    (fun n ↦ integrable_configurationLaplace (μ n) (hX n) hf.measurable hf₀)
    (fun n ↦ integrable_configurationLaplace (μ n) (hY n) hf.measurable hf₀)
  refine hy.congr_dist (h.congr fun n ↦ ?_)
  rw [dist_comm,Real.dist_eq]
  rfl

end NHBandPoisson
