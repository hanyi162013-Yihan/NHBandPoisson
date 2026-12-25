module

public import ExpandedPartitionPoisson
public import NHBandPoisson.ConfigurationWindowCountComparison
public import NHBandPoisson.FiniteWindowMeanIntensity
public import NHBandPoisson.ExpandedCountCoupling

/-! Section 7.3, final comparison. Keep all spectra on the same probability
space. The density estimates allow arbitrary bounded Borel windows, even
when the boundary has positive area. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal Topology NNReal

namespace NHBandPoisson

private theorem expanded_leaf_count_eq_sum {I : Type*} [Fintype I] (x : I → ℂ) (B : Set ℂ) :
    (finitePointWindowCount x B : ℝ) = ∑ j, B.indicator (1 : ℂ → ℝ) (x j) := by
  classical
  rw [finitePointWindowCount, Finset.card_filter, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : x j ∈ B <;> simp [hj]

/-- The cut and the ring have asymptotically equal counts in L¹ in the
coupling given by deleting precisely the edges of the chosen partition. -/
theorem expanded_partition_window_comparison {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    {B : Set ℂ} (hB : MeasurableSet B) (hBb : Bornology.IsBounded B) :
    let s := poissonCutScale W L z
    Tendsto (fun n ↦ ∫ A : BandMatrix (W n) (L n),
      |(scaledBandWindowCount (s n) (z n) B A : ℝ) -
        (finitePointWindowCount ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) B : ℝ)|
        ∂matrixLaw (W n) (L n)) atTop (𝓝 0) := by
  intro s
  let μ n := matrixLaw (W n) (L n)
  let X (n : ℕ) (A : BandMatrix (W n) (L n)) := fun j ↦ (s n:ℂ)*(orderedEigenvalues A j-z n)
  let Y (n : ℕ) (A : BandMatrix (W n) (L n)) := (P n).unfoldedRingLeafEigenvalues (s n) (z n) A
  have hX n : Measurable (X n) := measurable_unfoldedRingEigenvalues _ _
  have hY n : Measurable (Y n) := (P n).measurable_unfoldedRingLeafEigenvalues _ _
  have harea (R : ℝ) (hR : 0<R) :
      ∃ C≥0, ∀ᶠ n in atTop, ∀ T : Set ℂ, MeasurableSet T → T ⊆ closedBall (0:ℂ) R →
      (∫ A, (∑ j,T.indicator (1:ℂ→ℝ) (X n A j)) +
        (∑ j,T.indicator (1:ℂ→ℝ) (Y n A j)) ∂μ n) ≤ C * volume.real T := by
    refine ⟨4,by norm_num,?_⟩
    have h := expanded_partition_density_counts_unfolded (L:=L) hδ hδ' hR.le zero_lt_one
      (Eventually.of_forall hW) (tendsto_expandedPartitionBlocks_div hW hb)
    filter_upwards [hP,h] with n hp hn T hT hs
    obtain ⟨hx,hy⟩ := hn (P n) hp.min _ (hz n) T hT hs
    rw [integral_add (integrable_configurationWindowCount _ (hX n) hT)
      (integrable_configurationWindowCount _ (hY n) hT)]
    simp_rw [scaledBandWindowCount_cast_eq_sum] at hx
    exact (add_le_add (sub_le_iff_le_add.mp (abs_le.mp hx).2)
      (sub_le_iff_le_add.mp (abs_le.mp hy).2)).trans_eq (by ring)
  simp_rw [scaledBandWindowCount_cast_eq_sum, expanded_leaf_count_eq_sum]
  exact tendsto_integral_abs_configurationWindowCount_sub_zero μ X Y hX hY harea
    (expanded_partition_disk_comparison hδ hδ' P hW hL hz hb hP) hB hBb

open FinitePlanarPoisson

/-- All counts use the same realization, without separation or assumptions
on the intersections of the windows. The assertion includes the actual
probability of disagreement and the induced distances between laws. -/
theorem expanded_partition_joint_comparison {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} {z : ℕ → ℂ} (P : ∀ n, OpenPathPartition (L n))
    (hW : ∀ n, 1 ≤ W n) (hL : ∀ n, 1 ≤ L n) (hz : ∀ n, z n ∈ bulk δ)
    (hb : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop)
    (hP : ∀ᶠ n in atTop, ExpandedBalancedPartition (W n) (L n) (P n))
    {I : Type} [Fintype I] {B : I → Set ℂ}
    (hB : ∀ i, MeasurableSet (B i)) (hBb : ∀ i, Bornology.IsBounded (B i)) :
    let s := poissonCutScale W L z
    let μ n := matrixLaw (W n) (L n)
    let X (n : ℕ) (A : BandMatrix (W n) (L n)) (i : I) := scaledBandWindowCount (s n) (z n) (B i) A
    let Y (n : ℕ) (A : BandMatrix (W n) (L n)) (i : I) :=
      finitePointWindowCount ((P n).unfoldedRingLeafEigenvalues (s n) (z n) A) (B i)
    Tendsto (fun n ↦ ∫ A, crossoverCountVectorCost (X n A) (Y n A) ∂μ n) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ (μ n).real {A | X n A ≠ Y n A}) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ countWassersteinOne ((μ n).map (X n)) ((μ n).map (Y n))) atTop (𝓝 0) ∧
    TendstoUniformly (fun n S ↦ |((μ n).map (X n)).real S - ((μ n).map (Y n)).real S|)
      (fun _ ↦ 0) atTop := by
  intro s μ X Y
  have hy n := (P n).measurable_unfoldedRingLeafEigenvalues (W:=W n) (s n) (z n)
  refine expanded_count_joint_tendsto μ X Y
    (fun n ↦ measurable_scaledBandWindowCountVector (s n) (z n) hB)
    (fun n ↦ Measurable.of_eval fun i ↦ measurable_finitePointWindowCount (hy n) (hB i)) ?_ ?_
  · exact fun n i ↦ ((integrable_scaledBandWindowCount_real (μ n) (s n) (z n) (hB i)).sub
      (integrable_finitePointWindowCount_real (μ n) (hy n) (hB i))).abs
  · exact fun i ↦ expanded_partition_window_comparison hδ hδ' P hW hL hz hb hP (hB i) (hBb i)

end NHBandPoisson

