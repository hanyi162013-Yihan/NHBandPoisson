module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed

/-! A fourth-root lag range makes geometric filter tails and the
squared number of boundary sites negligible at the critical scale. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

def crossoverCompactCubicTruncationRange (L : ℕ) : ℕ :=
  L.sqrt.sqrt

theorem crossoverCompactCubicTruncationRange_bounds (L : ℕ) :
    let N := crossoverCompactCubicTruncationRange L
    N^4≤L ∧ L<(N+1)^4 := by
  intro N
  have h : N*N≤L.sqrt := Nat.le_sqrt.mp (le_rfl : N≤L.sqrt.sqrt)
  have h' : L.sqrt<(N+1)*(N+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self N)
  have h₁ := Nat.le_sqrt.mp h
  have h₂ := Nat.sqrt_lt.mp h'
  constructor
  · calc
      _ = (N*N)*(N*N) := by ring
      _ ≤ _ := h₁
  · calc
      _ < ((N+1)*(N+1))*((N+1)*(N+1)) := h₂
      _ = _ := by ring

theorem tendsto_crossoverCompactCubicTruncationRange_atTop (L : ℕ→ℕ)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun n ↦ crossoverCompactCubicTruncationRange (L n)) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [hL.eventually_ge_atTop ((k*k)*(k*k))] with n hn
  change k≤(L n).sqrt.sqrt
  exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr hn)

theorem tendsto_crossoverCompactCubicTruncationRange_sq_div (L : ℕ→ℕ)
    (hL : Tendsto L atTop atTop) :
    Tendsto (fun n ↦ (crossoverCompactCubicTruncationRange (L n):ℝ)^2/(L n:ℝ)) atTop (𝓝 0) := by
  let N n := crossoverCompactCubicTruncationRange (L n)
  have hN := tendsto_crossoverCompactCubicTruncationRange_atTop L hL
  have hC : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hB : Tendsto (fun n ↦ ((N n:ℝ)^2)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,inv_pow,zero_pow (by decide : (2:ℕ)≠0)] using
      (tendsto_inv_atTop_zero.comp hC).pow 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall (fun _ ↦ by positivity)) ?_
  filter_upwards [hN.eventually_ge_atTop 1,hL.eventually_ge_atTop 1] with n hn hl
  have hN₀ : 0<(N n:ℝ) := Nat.cast_pos.mpr (show 0<N n from hn)
  have hL₀ : 0<(L n:ℝ) := Nat.cast_pos.mpr (show 0<L n from hl)
  have hBound : (N n:ℝ)^4≤L n := by exact_mod_cast (crossoverCompactCubicTruncationRange_bounds (L n)).1
  change (N n:ℝ)^2/(L n:ℝ)≤((N n:ℝ)^2)⁻¹
  rw [← one_div,div_le_div_iff₀ hL₀ (sq_pos_of_pos hN₀),one_mul,← pow_add]
  exact hBound

theorem tendsto_crossoverCompactCubicTruncationRange_geometric (L : ℕ→ℕ)
    (hL : Tendsto L atTop atTop) {r : ℝ} (hr₀ : 0≤r) (hr : r<1) :
    Tendsto (fun n ↦ (L n:ℝ)*r^(crossoverCompactCubicTruncationRange (L n))) atTop (𝓝 0) := by
  let N n := crossoverCompactCubicTruncationRange (L n)
  have hN := tendsto_crossoverCompactCubicTruncationRange_atTop L hL
  have hB : Tendsto (fun n ↦ 16*((N n:ℝ)^4*r^(N n))) atTop (𝓝 0) := by
    have h := (tendsto_pow_const_mul_const_pow_of_lt_one 4 hr₀ hr).comp hN
    simpa only [Function.comp_def,mul_zero] using h.const_mul 16
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall (fun _ ↦ by positivity)) ?_
  filter_upwards [hN.eventually_ge_atTop 1] with n hn
  have hBound : (L n:ℝ)<((N n:ℝ)+1)^4 := by
    exact_mod_cast (crossoverCompactCubicTruncationRange_bounds (L n)).2
  have h₁ : (1:ℝ)≤N n := by exact_mod_cast hn
  change (L n:ℝ)*r^(N n)≤_
  calc
    _ ≤ ((N n:ℝ)+1)^4*r^(N n) := mul_le_mul_of_nonneg_right hBound.le (pow_nonneg hr₀ _)
    _ ≤ (2*(N n:ℝ))^4*r^(N n) := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (by linarith only [h₁]) _) (pow_nonneg hr₀ _)
    _ = _ := by ring

end NHBandPoisson
