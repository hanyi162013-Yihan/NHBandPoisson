module

public import NHBandPoisson.PoissonNearPartition
public import NHBandPoisson.PoissonFullRangeReduction

/-! Section 7.3. Use the same partition on both sides of (6.3).
Here b = min(√N/W, N^(1/8)), each piece has between ⌊W b⌋ and
2⌊W b⌋ blocks and its two margins have width 3⌈W √b⌉ each. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def expandedPartitionScale (W L : ℕ) : ℝ :=
  min (poissonAspectRoot W L) (((W*L:ℕ):ℝ)^(1/8:ℝ))

def expandedPartitionBlocks (W L : ℕ) := ⌊(W:ℝ)*expandedPartitionScale W L⌋₊

def expandedPartitionDepth (W L : ℕ) := ⌈(W:ℝ)*Real.sqrt (expandedPartitionScale W L)⌉₊

def expandedPartitionCore (W L n : ℕ) : Finset (Site W n) :=
  Finset.univ.filter fun i ↦
    3*expandedPartitionDepth W L ≤ i.1.val ∧ i.1.val+3*expandedPartitionDepth W L<n

/-- The mark scale s in (7.5). -/
def expandedPartitionMark (W L : ℕ) : ℝ :=
  if poissonAspectRoot W L ^ 3 ≤ (W:ℝ) then (W:ℝ) else 1

theorem expandedPartitionMark_pos {W : ℕ} (hw : 1 ≤ W) (L : ℕ) :
    0 < expandedPartitionMark W L := by
  unfold expandedPartitionMark
  split <;> positivity

theorem expandedPartitionScale_near {W L : ℕ} (hw : 1 ≤ W) (hl : 1 ≤ L)
    (h : poissonAspectRoot W L ^ 3 ≤ (W:ℝ)) :
    expandedPartitionScale W L = poissonAspectRoot W L :=
  min_eq_left ((poissonAspectRoot_near_iff hw hl).mp h)

theorem expandedPartitionScale_far {W L : ℕ} (hw : 1 ≤ W) (hl : 1 ≤ L)
    (h : ¬poissonAspectRoot W L ^ 3 ≤ (W:ℝ)) :
    expandedPartitionScale W L = ((W*L:ℕ):ℝ)^(1/8:ℝ) :=
  min_eq_right (lt_of_not_ge (mt (poissonAspectRoot_near_iff hw hl).mpr h)).le

theorem expandedPartitionDepth_ge {W : ℕ} (hw : 1 ≤ W) (L : ℕ) :
    Real.sqrt (expandedPartitionScale W L) ≤ (expandedPartitionDepth W L:ℝ) / W := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < W),mul_comm]
  exact Nat.le_ceil _

theorem expandedPartitionBlocks_bounds {W L : ℕ} (hw : 1 ≤ W)
    (hb : 2 ≤ expandedPartitionScale W L) :
    W ≤ expandedPartitionBlocks W L ∧ expandedPartitionBlocks W L ≤ L := by
  have hs : 1 ≤ expandedPartitionScale W L := (by norm_num : (1:ℝ) ≤ 2).trans hb
  have hu : expandedPartitionScale W L ≤ poissonAspectRoot W L := min_le_left _ _
  have hz : (0:ℝ) < W := by positivity
  refine ⟨Nat.le_floor (le_mul_of_one_le_right hz.le hs),?_⟩
  have ha : 1 ≤ poissonAspectRoot W L := hs.trans hu
  have h : (expandedPartitionBlocks W L:ℝ) ≤ L := by
    calc
      _ ≤ (W:ℝ)*expandedPartitionScale W L := Nat.floor_le (by have := zero_le_one.trans hs; positivity)
      _ ≤ (W:ℝ)*poissonAspectRoot W L^2 :=
        mul_le_mul_of_nonneg_left (hu.trans (by nlinarith)) hz.le
      _ = _ := by rw [poissonAspectRoot_sq hw,mul_div_cancel₀ _ hz.ne']
  exact_mod_cast h

theorem expandedPartitionBlocks_ge {W L : ℕ} (hw : 1 ≤ W) {M : ℝ}
    (hb : M+1 ≤ expandedPartitionScale W L) :
    M ≤ (expandedPartitionBlocks W L:ℝ)/W := by
  have hw' : (1:ℝ) ≤ W := by exact_mod_cast hw
  apply (le_div_iff₀ (by positivity : (0:ℝ)<W)).mpr
  have hf : (W:ℝ)*expandedPartitionScale W L < (expandedPartitionBlocks W L:ℝ)+1 :=
    Nat.lt_floor_add_one _
  nlinarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) W)]

variable {W L : ℕ → ℕ}

theorem tendsto_expandedPartitionScale (hw : ∀ i, 1 ≤ W i)
    (ha : Tendsto (fun i ↦ poissonAspectRoot (W i) (L i)) atTop atTop) :
    Tendsto (fun i ↦ expandedPartitionScale (W i) (L i)) atTop atTop := by
  have hl := tendsto_length_of_poissonAspectRoot hw ha
  have hN : Tendsto (fun i ↦ W i*L i) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_left (L i) (hw i)) hl
  have hr := (tendsto_rpow_atTop (show (0:ℝ)<1/8 by norm_num)).comp
    (tendsto_natCast_atTop_atTop.comp hN)
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [ha.eventually_ge_atTop M,hr.eventually_ge_atTop M] with i hi hj
  exact le_min hi hj

theorem tendsto_expandedPartitionBlocks_div (hw : ∀ i, 1 ≤ W i)
    (ha : Tendsto (fun i ↦ poissonAspectRoot (W i) (L i)) atTop atTop) :
    Tendsto (fun i ↦ (expandedPartitionBlocks (W i) (L i):ℝ)/W i) atTop atTop := by
  refine tendsto_atTop.mpr fun M ↦ ?_
  filter_upwards [(tendsto_expandedPartitionScale hw ha).eventually_ge_atTop (M+1)]
    with i hi
  exact expandedPartitionBlocks_ge (hw i) hi

end NHBandPoisson

