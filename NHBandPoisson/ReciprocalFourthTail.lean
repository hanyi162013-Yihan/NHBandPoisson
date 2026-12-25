module

public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.Order.Field

/-! Telescoping reciprocal cubes bound the tail of reciprocal fourth powers. -/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace NHBandPoisson

theorem sum_reciprocal_fourth_succ_tail_le (N M : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range M, 1 / (((N + k : ℕ) : ℝ) + 1)^4) ≤
      1 / (3 * (N : ℝ)^3) := by
  let g (k : ℕ) : ℝ := 1 / (3 * (((N + k : ℕ) : ℝ))^3)
  have hStep (k : ℕ) :
      1 / (((N+k : ℕ) : ℝ) + 1)^4 ≤ g k - g (k+1) := by
    let x : ℝ := (N+k : ℕ)
    have hx : 0 < x := by
      change 0 < ((N+k : ℕ) : ℝ)
      exact_mod_cast Nat.add_pos_left hN k
    have hx₁ : 0 < x + 1 := by positivity
    have he : g (k+1) = 1 / (3 * (x+1)^3) := by simp [g, x, add_assoc]
    rw [he]
    change 1 / (x+1)^4 ≤ 1 / (3*x^3) - 1 / (3*(x+1)^3)
    have hp : 0 < 3*x^3*(x+1)^4 := by positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    field_simp [hx.ne', hx₁.ne']
    nlinarith [sq_nonneg x]
  calc
    _ ≤ ∑ k ∈ Finset.range M, (g k - g (k+1)) :=
      Finset.sum_le_sum fun k _ ↦ hStep k
    _ = -(∑ k ∈ Finset.range M, (g (k+1)-g k)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (neg_sub _ _).symm
    _ = g 0 - g M := by rw [Finset.sum_range_sub]; ring
    _ ≤ _ := by
      have h : 0 ≤ g M := by unfold g; positivity
      simpa [g] using sub_le_self (g 0) h

theorem summable_reciprocal_fourth_succ_tail (N : ℕ) :
    Summable (fun k : ℕ ↦ 1 / (((N+k : ℕ) : ℝ) + 1)^4) := by
  have h := (summable_nat_add_iff (N+1)).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (4:ℕ)))
  exact h.congr fun k ↦ by
    congr 2
    push_cast
    ring

theorem tsum_reciprocal_fourth_succ_tail_le (N : ℕ) (hN : 0 < N) :
    (∑' k : ℕ, 1 / (((N+k : ℕ) : ℝ) + 1)^4) ≤ 1 / (3*(N:ℝ)^3) :=
  le_of_tendsto (summable_reciprocal_fourth_succ_tail N).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun M ↦ sum_reciprocal_fourth_succ_tail_le N M hN)

theorem le_tsum_reciprocal_fourth_succ_tail (N : ℕ) :
    1 / (3*((N:ℝ)+1)^3) ≤ (∑' k : ℕ, 1 / (((N+k : ℕ) : ℝ) + 1)^4) := by
  let g (k : ℕ) : ℝ := 1 / (3 * ((((N+k : ℕ) : ℝ) + 1))^3)
  have hStep (k : ℕ) :
      g k-g (k+1) ≤ 1 / (((N+k : ℕ) : ℝ) + 1)^4 := by
    let x : ℝ := ((N+k:ℕ):ℝ)+1
    have hx : 0 < x := by unfold x; positivity
    have hx₁ : 0 < x+1 := by positivity
    have he : g (k+1) = 1/(3*(x+1)^3) := by simp [g,x,add_assoc]
    rw [he]
    change 1/(3*x^3) - 1/(3*(x+1)^3) ≤ 1/(x^4)
    have hp : 0 < 3*x^4*(x+1)^3 := by positivity
    apply (mul_le_mul_iff_right₀ hp).mp
    field_simp [hx.ne',hx₁.ne']
    nlinarith [sq_nonneg x]
  have hFinite (M : ℕ) : g 0-g M ≤ ∑ k ∈ Finset.range M, 1/(((N+k:ℕ):ℝ)+1)^4 := by
    calc
      _ = -(∑ k ∈ Finset.range M, (g (k+1)-g k)) := by rw [Finset.sum_range_sub]; ring
      _ = ∑ k ∈ Finset.range M, (g k-g (k+1)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ neg_sub _ _
      _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hStep k
  have hG : Tendsto g atTop (𝓝 0) := by
    have h := (((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop).comp
      (tendsto_add_atTop_nat (N+1))).pow 3
    have ht := h.const_mul (1/3 : ℝ)
    refine (show Tendsto (fun k : ℕ ↦ (1/3 : ℝ) * (((k+(N+1):ℕ):ℝ)⁻¹)^3)
      atTop (𝓝 0) by simpa using ht).congr fun k ↦ ?_
    dsimp only [g]
    push_cast
    simp only [one_div, inv_pow, mul_inv_rev]
    ring_nf
  have h := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hG)
    (summable_reciprocal_fourth_succ_tail N).hasSum.tendsto_sum_nat (Eventually.of_forall hFinite)
  simpa [g] using h

theorem tendsto_cube_mul_tsum_reciprocal_fourth_succ_tail :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^3 * (∑' k : ℕ, 1/(((N+k:ℕ):ℝ)+1)^4))
      atTop (𝓝 (1/3:ℝ)) := by
  have hRatio : Tendsto (fun N : ℕ ↦ (N:ℝ)/((N:ℝ)+1)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun N : ℕ ↦ (1:ℝ)/((N:ℝ)+1)) atTop (𝓝 0))
    refine (show Tendsto (fun N : ℕ ↦ 1-(1:ℝ)/((N:ℝ)+1)) atTop (𝓝 1) by simpa using h).congr fun N ↦ ?_
    have hn : 0 < (N:ℝ)+1 := by positivity
    field_simp [hn.ne'] <;> ring
  have hLow : Tendsto (fun N : ℕ ↦ (1/3:ℝ)*((N:ℝ)/((N:ℝ)+1))^3) atTop (𝓝 (1/3:ℝ)) := by
    simpa using (hRatio.pow 3).const_mul (1/3:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow tendsto_const_nhds ?_ ?_
  · apply Eventually.of_forall
    intro N
    have h := mul_le_mul_of_nonneg_left (le_tsum_reciprocal_fourth_succ_tail N)
      (show 0 ≤ (N:ℝ)^3 by positivity)
    exact (show (1/3:ℝ)*((N:ℝ)/((N:ℝ)+1))^3 =
      (N:ℝ)^3*(1/(3*((N:ℝ)+1)^3)) by
        have hn : 0 < (N:ℝ)+1 := by positivity
        field_simp [hn.ne'] <;> ring).le.trans h
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hn : 0 < (N:ℝ) := by exact_mod_cast hN
    calc
      _ ≤ (N:ℝ)^3*(1/(3*(N:ℝ)^3)) :=
        mul_le_mul_of_nonneg_left (tsum_reciprocal_fourth_succ_tail_le N hN) (by positivity)
      _ = _ := by field_simp [hn.ne']

end NHBandPoisson
