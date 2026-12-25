module

public import NHBandPoisson.ExpandedPartitionLaplaceLinear

/-! First moments for the literal balanced partition. The path statistic
is obtained directly from the one-point result for Y, independently of
any matching with X. -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Metric
open scoped Topology

namespace NHBandPoisson

variable {δ : ℝ} {W L : ℕ → ℕ} {z : ℕ → ℂ}

theorem expanded_partition_linear_Y (hδ : 0<δ) (hδ' : δ<1)
    (P : ∀ n, OpenPathPartition (L n))
    (hZ : ∀ n, z n ∈ bulk δ) (hW : ∀ n, 1≤W n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    {g : ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g)
    (hg₀ : ∀ x, 0 ≤ g x) (hg₁ : ∀ x, g x ≤ 1) :
    Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n), ∑ j, g
      ((P n).unfoldedRingLeafEigenvalues (poissonCutScale W L z n) (z n) A j)
      ∂matrixLaw (W n) (L n)) atTop (𝓝 (∫ x, g x)) := by
  obtain ⟨R,hR,hs⟩ := hc.isBounded.subset_ball_lt 0 (0:ℂ)
  have hG : 0 ≤ ∫ x, g x := integral_nonneg hg₀
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε / ((∫ x, g x)+1)
  have hη : 0<η := by unfold η; positivity
  have hsmall : η * (∫ x, g x) < ε := by
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (lt_add_one _) hη) ?_
    exact div_mul_cancel₀ _ (by positivity)
  have h := expanded_partition_density_counts_unfolded (L:=L) hδ hδ' hR.le hη
    (Eventually.of_forall hW) (tendsto_expandedPartitionBlocks_div hW hb)
  filter_upwards [hP,h] with n hp hn
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (expanded_partition_test_of_counts (matrixLaw (W n) (L n))
    ((P n).measurable_unfoldedRingLeafEigenvalues _ _) hg hc hg₀ hg₁
    (hs.trans ball_subset_closedBall) ?_) hsmall
  exact fun U hU hsub ↦ (hn (P n) hp.min _ (hZ n) U hU hsub).2

theorem expanded_partition_disk_mass (hδ : 0<δ) (hδ' : δ<1)
    (P : ∀ n, OpenPathPartition (L n))
    (hZ : ∀ n, z n ∈ bulk δ) (hW : ∀ n, 1≤W n)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n)) :
    let s := poissonCutScale W L z
    ∀ R>0, ∃ D≥0, ∀ᶠ n in atTop,
      (∫ A : BandMatrix (W n) (L n), configurationDiskCount
        (fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)) 0 R +
        configurationDiskCount ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) 0 R
        ∂matrixLaw (W n) (L n)) ≤ D := by
  intro s R hR
  refine ⟨4 * volume.real (ball (0:ℂ) R),by positivity,?_⟩
  have h := expanded_partition_density_counts_unfolded (L:=L) hδ hδ' hR.le zero_lt_one
    (Eventually.of_forall hW) (tendsto_expandedPartitionBlocks_div hW hb)
  filter_upwards [hP,h] with n hp hn
  obtain ⟨hx,hy⟩ := hn (P n) hp.min _ (hZ n) (ball (0:ℂ) R) measurableSet_ball ball_subset_closedBall
  rw [integral_add (integrable_configurationDiskCount _ (measurable_unfoldedRingEigenvalues _ _) _ _)
    (integrable_configurationDiskCount _ ((P n).measurable_unfoldedRingLeafEigenvalues _ _) _ _)]
  simp_rw [configurationDiskCount_eq_finitePointWindowCount]
  change |(∫ A : BandMatrix (W n) (L n), (scaledBandWindowCount (s n) (z n) (ball 0 R) A:ℝ)
    ∂matrixLaw (W n) (L n)) - volume.real (ball (0:ℂ) R)| ≤ 1 * volume.real (ball (0:ℂ) R) at hx
  have hy' : |(∫ A : BandMatrix (W n) (L n), configurationDiskCount
      ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) 0 R ∂matrixLaw (W n) (L n))
      - volume.real (ball (0:ℂ) R)| ≤ 1 * volume.real (ball (0:ℂ) R) := hy
  simp_rw [configurationDiskCount_eq_finitePointWindowCount] at hy'
  unfold scaledBandWindowCount at hx
  linarith only [(abs_le.mp hx).2,(abs_le.mp hy').2]

end NHBandPoisson
