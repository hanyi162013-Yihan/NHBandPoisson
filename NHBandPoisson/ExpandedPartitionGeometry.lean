module

public import NHBandPoisson.ExpandedPartitionScale

/-! Section 7.3, Step 1. A balanced partition with the exact floor,
ceiling and rim widths, independent of the test window and the center. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem expandedPartition_rim_fraction {W L n : ℕ} (hW : 1≤W)
    (hb : 2≤expandedPartitionScale W L) (hn : expandedPartitionBlocks W L≤n) :
    6*(expandedPartitionDepth W L:ℝ)/(n:ℝ) ≤ 24/Real.sqrt (expandedPartitionScale W L) := by
  let b := expandedPartitionScale W L
  change 2≤b at hb
  have hb₀ : 0<b := by linarith
  have ht := Real.sqrt_pos_of_pos hb₀
  have ht₁ : 1≤Real.sqrt b := by simpa using Real.sqrt_le_sqrt (show 1≤b by linarith)
  have hw : (1:ℝ)≤W := by exact_mod_cast hW
  have hw₀ : (0:ℝ)<W := zero_lt_one.trans_le hw
  have hwb : 2≤(W:ℝ)*b := hb.trans (le_mul_of_one_le_left hb₀.le hw)
  have hfloor : (W:ℝ)*b<(n:ℝ)+1 := (Nat.lt_floor_add_one _).trans_le
    (add_le_add_left (show (expandedPartitionBlocks W L:ℝ)≤n by exact_mod_cast hn) _)
  have hn₀ : (0:ℝ)<n := by linarith
  have hceil : (expandedPartitionDepth W L:ℝ)<(W:ℝ)*Real.sqrt b+1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hd : (expandedPartitionDepth W L:ℝ)≤2*((W:ℝ)*Real.sqrt b) := by
    linarith [one_le_mul_of_one_le_of_one_le hw ht₁]
  apply (div_le_div_iff₀ hn₀ ht).mpr
  calc
    _ ≤ 6*(2*((W:ℝ)*Real.sqrt b))*Real.sqrt b := by gcongr
    _ = 12*((W:ℝ)*b) := by linear_combination 12*(W:ℝ)*Real.sq_sqrt hb₀.le
    _ ≤ _ := by linarith

theorem expandedPartition_site_fraction {W L n : ℕ} (hw : 1 ≤ W)
    (hb : 2 ≤ expandedPartitionScale W L) (hn : n ≤ 2*expandedPartitionBlocks W L) :
    ((W*n:ℕ):ℝ)/((W*L:ℕ):ℝ) ≤ 2/expandedPartitionScale W L := by
  have hu : expandedPartitionScale W L ≤ poissonAspectRoot W L := min_le_left _ _
  have hf : expandedPartitionBlocks W L ≤ poissonNearBlocks W L :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  exact (poissonNear_site_fraction hw (hb.trans hu)
    (hn.trans (Nat.mul_le_mul_left 2 hf))).trans
      (div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le zero_lt_two hb) hu)

theorem expandedPartition_scale_pow (W L : ℕ) :
    (((W*L:ℕ):ℝ)^(1/8:ℝ))^4 = Real.sqrt ((W*L:ℕ):ℝ) := by
  rw [← Real.rpow_mul_natCast (by positivity),Real.sqrt_eq_rpow]
  norm_num

theorem expandedPartition_dimension {W L : ℕ} (hb : 0 ≤ expandedPartitionScale W L) :
    expandedPartitionScale W L ^ 4 ≤ Real.sqrt ((W*L:ℕ):ℝ) :=
  (pow_le_pow_left₀ hb (min_le_right _ _) 4).trans_eq (expandedPartition_scale_pow W L)

theorem expandedPartition_leaf_sites {W L n : ℕ} (hw : 1 ≤ W)
    (hb : 2 ≤ expandedPartitionScale W L) (hn : n ≤ 2*expandedPartitionBlocks W L)
    (h : ¬ n ≤ W^2) :
    ((W*n:ℕ):ℝ) / Real.sqrt ((W*L:ℕ):ℝ) ≤ 8/expandedPartitionScale W L := by
  let b := expandedPartitionScale W L
  have h₀ : 0 < b := lt_of_lt_of_le zero_lt_two hb
  have hw' : 0 < (W:ℝ) := by positivity
  have hf : (expandedPartitionBlocks W L:ℝ) ≤ W*b := Nat.floor_le (by positivity)
  have h₁ : (n:ℝ) ≤ 2*((W:ℝ)*b) :=
    (show (n:ℝ) ≤ 2*(expandedPartitionBlocks W L:ℝ) by exact_mod_cast hn).trans (by gcongr)
  have h₂ : (W:ℝ) ≤ 2*b := by
    apply le_of_mul_le_mul_left _ hw'
    rw [← sq]
    have h₃ : (W:ℝ)^2 < n := by exact_mod_cast Nat.lt_of_not_ge h
    exact h₃.le.trans (h₁.trans_eq (by ring))
  refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos h₀ 4)
    (expandedPartition_dimension h₀.le)).trans ?_
  rw [Nat.cast_mul]
  calc
    _ ≤ (2*b)*(2*((2*b)*b))/b^4 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul h₂ (h₁.trans (by gcongr)) (Nat.cast_nonneg _) (by positivity)
    _ = 8/b := by field_simp; ring

/-- All bounds in Steps 1 and 2 are simultaneous over the leaves.
In particular, if the length exceeds W² then the number of sites
divided by √N is bounded by 8/b. -/
structure ExpandedBalancedPartition (W L : ℕ) (P : OpenPathPartition L) : Prop where
  large : 2 ≤ expandedPartitionScale W L
  spans : W ≤ expandedPartitionBlocks W L
  min : P.minimumLength (expandedPartitionBlocks W L)
  max : ∀ i : P.Leaf, P.leafLength i < 2*expandedPartitionBlocks W L
  rim : ∀ i : P.Leaf, 6*(expandedPartitionDepth W L:ℝ)/(P.leafLength i:ℝ)
    ≤ 24/Real.sqrt (expandedPartitionScale W L)
  sites : ∀ i : P.Leaf, ((W*P.leafLength i:ℕ):ℝ)/((W*L:ℕ):ℝ) ≤ 2/expandedPartitionScale W L
  long : ∀ i : P.Leaf, W^2 < P.leafLength i →
    ((W*P.leafLength i:ℕ):ℝ)/Real.sqrt ((W*L:ℕ):ℝ) ≤ 8/expandedPartitionScale W L

theorem expanded_balanced_partition {W L : ℕ} (hw : 1 ≤ W) (hb : 2 ≤ expandedPartitionScale W L) :
    ∃ P : OpenPathPartition L, ExpandedBalancedPartition W L P := by
  obtain ⟨hk,hL⟩ := expandedPartitionBlocks_bounds hw hb
  obtain ⟨P,hmin,hmax,_⟩ := OpenPathPartition.exists_lengthControlledPartition
    ((show 0 < W from hw).trans_le hk) hL
  exact ⟨P,hb,hk,hmin,hmax,
    fun i ↦ expandedPartition_rim_fraction hw hb (P.leafLength_ge_of_minimumLength hmin i),
    fun i ↦ expandedPartition_site_fraction hw hb (hmax i).le,
    fun i h ↦ expandedPartition_leaf_sites hw hb (hmax i).le h.not_ge⟩

theorem exists_expandedPartition {W L : ℕ → ℕ} (hw : ∀ n, 1 ≤ W n) (hl : ∀ n, 1 ≤ L n)
    (h : Tendsto (fun n ↦ (W n:ℝ)/Real.sqrt ((W n*L n:ℕ):ℝ)) atTop (𝓝 0)) :
    ∃ P : ∀ n, OpenPathPartition (L n), ∀ᶠ n in atTop,
      ExpandedBalancedPartition (W n) (L n) (P n) := by
  classical
  have he (n) : ∃ P : OpenPathPartition (L n), 2 ≤ expandedPartitionScale (W n) (L n) →
      ExpandedBalancedPartition (W n) (L n) P := by
    by_cases hb : 2 ≤ expandedPartitionScale (W n) (L n)
    · obtain ⟨P,hP⟩ := expanded_balanced_partition (hw n) hb
      exact ⟨P,fun _ ↦ hP⟩
    · exact ⟨.single _,fun hi ↦ (hb hi).elim⟩
  choose P hP using he
  exact ⟨P,((tendsto_expandedPartitionScale hw (tendsto_poissonAspectRoot hw hl h)).eventually_ge_atTop
    2).mono hP⟩

end NHBandPoisson

