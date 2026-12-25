module

public import NHBandPoisson.ExpandedPartitionRate
public import NHBandPoisson.ExpandedFarColumn
public import NHBandPoisson.RevisedCoreExponentialComparison
public import NHBandPoisson.UnfoldedDiskGeometry

/-! Equation (7.5), uniformly over the core sites of all pieces in the
same partition. Both estimates are applied to the same coupling and
the same choice of the two integer margins. No condition on the
growth of W is needed. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

open scoped Topology


theorem expandedPartitionDepth_pos {W L : ℕ} (hw : 1 ≤ W)
    (hb : 2 ≤ expandedPartitionScale W L) : 1 ≤ expandedPartitionDepth W L := by
  exact Nat.ceil_pos.mpr (mul_pos (by positivity)
    (Real.sqrt_pos_of_pos (lt_of_lt_of_le zero_lt_two hb)))

private theorem expandedPartition_column_mono {W L : ℕ} {C D a d : ℝ} (hC : 0 ≤ C)
    (hCD : C ≤ D) (hd : d ≤ a) :
    C * Real.exp (-a*(expandedPartitionDepth W L:ℝ)/W) ≤
      D * Real.exp (-d*(expandedPartitionDepth W L:ℝ)/W) := by
  have hD := hC.trans hCD
  gcongr

theorem expanded_partition_columns {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∃ d > 0, ∃ C > 0, ∀ W L : ℕ, 1 ≤ W → 1 ≤ L → 2 ≤ expandedPartitionScale W L →
      ∀ P : OpenPathPartition L, ∀ j : P.Leaf,
      ∀ i ∈ expandedPartitionCore W L (P.leafLength j), ∀ w ∈ bulk δ,
      Integrable (revisedCoreDifference P j i w) (matrixLaw W L) ∧
      (∫ X, revisedCoreDifference P j i w X ∂matrixLaw W L) ≤
        expandedPartitionError W L 40 C d := by
  obtain ⟨a,ha,A,hA,H⟩ := revisedCore_exponential_leaf δ hδ hδ'
  obtain ⟨b,hb,B,hB,G⟩ := expandedFarColumn_leaf_mean δ hδ hδ'
  refine ⟨min a b,lt_min ha hb,max A B,hB.trans_le (le_max_right _ _),?_⟩
  intro W L hw hl hs P j i hi w hz
  obtain ⟨h₁,h₂⟩ := (Finset.mem_filter.mp hi).2
  have hd := expandedPartitionDepth_pos hw hs
  obtain ⟨hI,hg⟩ := G W L _ hw hd P j i h₁ h₂ w hz
  refine ⟨hI,?_⟩
  by_cases h : poissonAspectRoot W L ^ 3 ≤ (W:ℝ)
  · have hL := (poissonNearBlocks_bounds hw
      (hs.trans (show expandedPartitionScale W L ≤ poissonAspectRoot W L from min_le_left _ _)) h).2.2.1
    have hnn : 0 ≤ᵐ[matrixLaw W L] revisedCoreDifference P j i w :=
      .of_forall fun _ ↦ norm_nonneg _
    have hu := H W L _ hw hL P j i h₁ h₂ w hz
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnn, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hu
    rw [expandedPartitionError,expandedPartitionCost,ite_eq_left h,mul_one]
    exact hu.trans (expandedPartition_column_mono hA (le_max_left _ _) (min_le_left _ _))
  · rw [expandedPartitionError,expandedPartitionCost,ite_eq_right h]
    exact hg.trans (expandedPartition_column_mono (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (min_le_right _ _))

theorem expanded_partition_shift {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (R : ℝ) :
    ∀ᶠ n in atTop, ∀ z ∈ bulk δ, ∀ u : ℂ, ‖u‖ ≤ R → z + u/(t n:ℂ) ∈ bulk (δ/2) := by
  filter_upwards [ht.eventually_ge_atTop (8*R/δ),ht.eventually_gt_atTop 0] with n hn ht' z hz u hu
  have hgeo : (‖u‖+0)/t n ≤ δ/8 := by
    apply (div_le_iff₀ ht').mpr
    linarith [(div_le_iff₀ hδ).mp hn]
  apply unfolded_closedBall_subset_bulk hδ hδ'.le ht' hz hgeo
  exact mem_closedBall_self (by simp)

theorem tendsto_expanded_sqrt_sites {W L : ℕ → ℕ} (hw : ∀ n, 1 ≤ W n)
    (ha : Tendsto (fun n ↦ poissonAspectRoot (W n) (L n)) atTop atTop) :
    Tendsto (fun n ↦ Real.sqrt ((W n*L n:ℕ):ℝ)) atTop atTop := by
  refine tendsto_atTop_mono ?_ ha
  intro n
  exact div_le_self (Real.sqrt_nonneg _) (by exact_mod_cast hw n)

/-- Equation (7.5) with the little-o condition expressed by an arbitrary
ε. It is simultaneous over all partitions, centers, offsets and core sites. -/
theorem poisson_equation_7_5 {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1)
    {W L : ℕ → ℕ} (hw : ∀ n, 1 ≤ W n) (hl : ∀ n, 1 ≤ L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0))
    (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ P : OpenPathPartition (L n), ∀ j : P.Leaf,
      ∀ i ∈ expandedPartitionCore (W n) (L n) (P.leafLength j),
      ∀ z ∈ bulk δ, ∀ u : ℂ, ‖u‖ ≤ R →
      let t := Real.sqrt ((W n*L n:ℕ):ℝ)
      let Δ := revisedCoreDifference P j i (z + u/(t:ℂ))
      Integrable Δ (matrixLaw (W n) (L n)) ∧
        (∫ X, Δ X ∂matrixLaw (W n) (L n)) ≤ ε * expandedPartitionMark (W n) (L n) / t := by
  have ha := tendsto_poissonAspectRoot hw hl h
  have ht := tendsto_expanded_sqrt_sites hw ha
  obtain ⟨d,hd,C,hC,H⟩ := expanded_partition_columns (half_pos hδ) (by linarith)
  have he := tendsto_expandedPartition_error hw hl ha 40 hC.le hd
  filter_upwards [(tendsto_expandedPartitionScale hw ha).eventually_ge_atTop 2,
    expanded_partition_shift hδ hδ' ht R,he.eventually_le_const hε] with n hb hu he' P j i hi z hz u hur
  intro t Δ
  obtain ⟨hI,hB⟩ := H _ _ (hw n) (hl n) hb P j i hi _ (hu z hz u hur)
  have hp := expandedPartitionMark_pos (hw n) (L n)
  have ht' : 0 < t := Real.sqrt_pos_of_pos (by exact_mod_cast Nat.mul_pos (hw n) (hl n))
  have hm := (mul_le_mul_of_nonneg_right (expandedPartitionFactor_ge (hw n) (L n))
    (expandedPartitionError_nonneg _ _ 40 hC.le d)).trans he'
  rw [div_mul_eq_mul_div,(div_le_iff₀ hp)] at hm
  exact ⟨hI,hB.trans ((le_div_iff₀ ht').mpr ((mul_comm _ _).trans_le hm))⟩

end NHBandPoisson

