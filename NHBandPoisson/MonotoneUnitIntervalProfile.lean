module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Monotonicity between points of a finite rational grid upgrades
pointwise convergence there to uniform convergence to a linear profile. -/

@[expose] public section

open Filter Metric Set
open scoped Topology

namespace NHBandPoisson

theorem eventually_uniform_unitInterval_of_monotone_grids
    {F : ℕ → ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hMono : ∀ᶠ n in atTop, MonotoneOn (F n) (Icc 0 1))
    (hGrid : ∀ m : ℕ, 0 < m → ∀ j ≤ m,
      Tendsto (fun n ↦ F n ((j:ℝ)/m)) atTop (𝓝 (c*((j:ℝ)/m)))) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ t ∈ Icc (0:ℝ) 1, |F n t-c*t| < ε := by
  intro ε hε
  obtain ⟨m,hm⟩ := exists_nat_gt (2*c/ε+1)
  have hM : 0 < (m:ℝ) := (show 0 ≤ 2*c/ε+1 by positivity).trans_lt hm
  have hM' : 0 < m := by exact_mod_cast hM
  have hGap : c/(m:ℝ) < ε/2 := by
    have h : 2*c/ε < (m:ℝ) := (lt_add_of_pos_right _ zero_lt_one).trans hm
    exact (div_lt_iff₀ hM).mpr (by nlinarith [(div_lt_iff₀ hε).mp h])
  have hG (j : Fin (m+1)) : ∀ᶠ n in atTop, |F n ((j.val:ℝ)/m)-c*((j.val:ℝ)/m)| < ε/2 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hGrid m hM' j.val (Nat.le_of_lt_succ j.isLt))
      (ε/2) (by positivity)
  filter_upwards [hMono,eventually_all.mpr hG] with n hMono hG
  intro t ht
  let x := (m:ℝ)*t
  have hx₀ : 0 ≤ x := mul_nonneg hM.le ht.1
  have hx₁ : x ≤ m := by dsimp only [x]; simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 hM.le
  let l := ⌊x⌋₊
  let u := ⌈x⌉₊
  have hl : l ≤ m := Nat.floor_le_of_le hx₁
  have hu : u ≤ m := Nat.ceil_le.mpr hx₁
  let a : ℝ := (l:ℝ)/m
  let b : ℝ := (u:ℝ)/m
  have ha : a ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg l) hM.le,(div_le_one hM).mpr (by exact_mod_cast hl)⟩
  have hb : b ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg u) hM.le,(div_le_one hM).mpr (by exact_mod_cast hu)⟩
  have hLo : a ≤ t := by
    apply (div_le_iff₀ hM).mpr
    rw [mul_comm t]
    exact Nat.floor_le hx₀
  have hHi : t ≤ b := by
    apply (le_div_iff₀ hM).mpr
    rw [mul_comm t]
    exact Nat.le_ceil x
  have hDL : t-a < 1/(m:ℝ) := by
    apply (lt_div_iff₀ hM).mpr
    rw [sub_mul,show a*(m:ℝ)=(l:ℝ) from div_mul_cancel₀ _ hM.ne',mul_comm t]
    change x-(⌊x⌋₊:ℝ) < 1
    linarith [Nat.lt_floor_add_one x]
  have hDU : b-t < 1/(m:ℝ) := by
    apply (lt_div_iff₀ hM).mpr
    rw [sub_mul,show b*(m:ℝ)=(u:ℝ) from div_mul_cancel₀ _ hM.ne',mul_comm t]
    change (⌈x⌉₊:ℝ)-x < 1
    linarith [Nat.ceil_lt_add_one hx₀]
  have hCL : c*t-c*a < ε/2 := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left hDL.le hc).trans_lt (by simpa only [mul_one_div] using hGap)
  have hCU : c*b-c*t < ε/2 := by
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left hDU.le hc).trans_lt (by simpa only [mul_one_div] using hGap)
  have hFL := hMono ha ht hLo
  have hFU := hMono ht hb hHi
  have hA : |F n a-c*a| < ε/2 := hG ⟨l,Nat.lt_succ_of_le hl⟩
  have hB : |F n b-c*b| < ε/2 := hG ⟨u,Nat.lt_succ_of_le hu⟩
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hA).1],by linarith [(abs_lt.mp hB).2]⟩

end NHBandPoisson
