module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Intervals

/-! A finite path with prescribed unit increments has a continuous
piecewise linear extension. Every increment of the extension splits
into an integer block and at most two fractional contributions. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson

def unitMeshWeight (u : ℝ) (j : ℕ) : ℝ :=
  max 0 (min 1 (u-j))

theorem continuous_unitMeshWeight (j : ℕ) : Continuous (fun u ↦ unitMeshWeight u j) := by
  unfold unitMeshWeight
  fun_prop

def unitMeshInterpolation (n : ℕ) (x : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, unitMeshWeight u j*x j

theorem continuous_unitMeshInterpolation (n : ℕ) (x : ℕ → ℝ) :
    Continuous (unitMeshInterpolation n x) :=
  continuous_finsetSum _ fun j _ ↦ (continuous_unitMeshWeight j).mul continuous_const

private theorem unitMeshWeight_eq_one {u : ℝ} {j : ℕ} (h : (j:ℝ)+1 ≤ u) :
    unitMeshWeight u j = 1 := by
  unfold unitMeshWeight
  rw [min_eq_left (by linarith),max_eq_right zero_le_one]

private theorem unitMeshWeight_eq_zero {u : ℝ} {j : ℕ} (h : u ≤ j) :
    unitMeshWeight u j = 0 := by
  unfold unitMeshWeight
  rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr h))]

private theorem unitMeshWeight_floor {u : ℝ} (hu : 0 ≤ u) :
    unitMeshWeight u ⌊u⌋₊ = u-(⌊u⌋₊:ℕ) := by
  have hl := Nat.floor_le hu
  have hr := Nat.lt_floor_add_one u
  unfold unitMeshWeight
  rw [min_eq_right (by linarith),max_eq_right (sub_nonneg.mpr hl)]

theorem unitMeshInterpolation_eq_prefix {n : ℕ} (x : ℕ → ℝ) {u : ℝ}
    (hu : 0 ≤ u) (hn : u ≤ n) :
    unitMeshInterpolation n x u =
      (∑ j ∈ Finset.range ⌊u⌋₊, x j)+(u-(⌊u⌋₊:ℕ))*x ⌊u⌋₊ := by
  let m := ⌊u⌋₊
  have hm : (m:ℝ) ≤ u := Nat.floor_le hu
  have hmn : m ≤ n := by exact_mod_cast hm.trans hn
  have hPrefix :
      (∑ j ∈ Finset.range m, unitMeshWeight u j*x j) = ∑ j ∈ Finset.range m, x j := by
    apply Finset.sum_congr rfl
    intro j hj
    have h : (j:ℝ)+1 ≤ (m:ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
    rw [unitMeshWeight_eq_one (h.trans hm),one_mul]
  change (∑ j ∈ Finset.range n, unitMeshWeight u j*x j) =
    (∑ j ∈ Finset.range m, x j)+(u-(m:ℝ))*x m
  rcases hmn.eq_or_lt with h | h
  · have he : u = (m:ℝ) := hm.antisymm' (by simpa only [h] using hn)
    rw [← h,hPrefix,he,sub_self,zero_mul,add_zero]
  · have hT : (∑ j ∈ Finset.range (m+1), unitMeshWeight u j*x j) =
        ∑ j ∈ Finset.range n, unitMeshWeight u j*x j := by
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt h))
      intro j _ hj
      have hJ : m+1 ≤ j := Nat.le_of_not_gt (fun hlt ↦ hj (Finset.mem_range.mpr hlt))
      have hc : (m:ℝ)+1 ≤ j := by exact_mod_cast hJ
      rw [unitMeshWeight_eq_zero ((Nat.lt_floor_add_one u).le.trans hc),zero_mul]
    rw [← hT,Finset.sum_range_succ,hPrefix]
    rw [show unitMeshWeight u m = u-(m:ℝ) from unitMeshWeight_floor hu]

theorem unitMeshInterpolation_zero (n : ℕ) (x : ℕ → ℝ) :
    unitMeshInterpolation n x 0 = 0 := by
  rw [unitMeshInterpolation_eq_prefix x le_rfl (Nat.cast_nonneg _)]
  simp

theorem unitMeshInterpolation_sub_of_same_floor {n : ℕ} (x : ℕ → ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ n) (he : ⌊u⌋₊ = ⌊v⌋₊) :
    unitMeshInterpolation n x v-unitMeshInterpolation n x u = (v-u)*x ⌊u⌋₊ := by
  rw [unitMeshInterpolation_eq_prefix x hu (huv.trans hv),
    unitMeshInterpolation_eq_prefix x (hu.trans huv) hv,← he]
  ring

theorem unitMeshInterpolation_sub_of_floor_lt {n : ℕ} (x : ℕ → ℝ) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ n) (hlt : ⌊u⌋₊ < ⌊v⌋₊) :
    let i := ⌊u⌋₊
    let j := ⌊v⌋₊
    unitMeshInterpolation n x v-unitMeshInterpolation n x u =
      ((i:ℝ)+1-u)*x i+(∑ k ∈ Finset.range (j-(i+1)), x (i+1+k))+(v-(j:ℝ))*x j := by
  intro i j
  have h : i+1≤j := Nat.succ_le_of_lt hlt
  have hSum : (∑ k ∈ Finset.range j, x k) =
      (∑ k ∈ Finset.range i, x k)+x i+(∑ k ∈ Finset.range (j-(i+1)), x (i+1+k)) := by
    conv_lhs =>
      rw [← Nat.add_sub_of_le h,Finset.sum_range_add,Finset.sum_range_succ]
  rw [unitMeshInterpolation_eq_prefix x hu (huv.trans hv),
    unitMeshInterpolation_eq_prefix x (hu.trans huv) hv]
  change (∑ k ∈ Finset.range j, x k)+(v-(j:ℝ))*x j-((∑ k ∈ Finset.range i, x k)+(u-(i:ℝ))*x i)=_
  rw [hSum]
  ring

end NHBandPoisson
