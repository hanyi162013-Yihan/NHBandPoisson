module

public import NHBandPoisson.CrossoverScalarFilteredCovarianceLimit

/-! Restoring the constant mode does not change the limiting
variance or adjacent covariance of the cyclic filter. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson

theorem tendsto_crossoverScalarAR_unpinned_covariance
    {δ q₀ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (h₀ : 0 ≤ q₀) (h₀' : q₀ ≤ 1 - δ)
    (q : ℕ → ℝ) (hq : Tendsto q atTop (𝓝 q₀))
    (hBulk : ∀ᶠ n in atTop, 0 ≤ q n ∧ q n ≤ 1 - δ)
    (l : ℕ → ℕ) (hl : Tendsto l atTop atTop) :
    let L (n : ℕ) := l n + 1
    let w (n : ℕ) := crossoverScalarARWeight (q n) (L n)
    Tendsto (fun n ↦ crossoverScalarFilterVariance (L n) (w n)) atTop (𝓝 (crossoverScalarInfiniteVariance q₀)) ∧
      Tendsto (fun n ↦ crossoverScalarFilterAdjacentCovariance (L n) (w n)) atTop
        (𝓝 (crossoverScalarARParameter q₀ * crossoverScalarInfiniteVariance q₀)) := by
  intro L w
  let c (n : ℕ) := (∑ j ∈ Finset.range (L n), w n j) ^ 2 / (L n : ℝ)
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun n ↦ Nat.le_succ (l n)) hl
  have hU : Tendsto (fun n ↦ ((12 / δ ^ 2) ^ 2) * (L n : ℝ)⁻¹) atTop (𝓝 0) := by
    have ht := (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp hL)).const_mul ((12 / δ ^ 2) ^ 2)
    rw [mul_zero] at ht
    exact ht
  have hc : Tendsto c atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    · exact Eventually.of_forall fun n ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
    · filter_upwards [hBulk] with n hn
      have hS := sum_abs_crossoverScalarARWeight_tail_le hn.1 hδ hδ' hn.2 (Nat.succ_pos (l n)) (Nat.zero_le (L n))
      rw [Nat.Ico_zero_eq_range, pow_zero, mul_one] at hS
      have h := (Finset.abs_sum_le_sum_abs _ _).trans hS
      unfold c
      rw [div_eq_mul_inv, ← sq_abs]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h 2) (by positivity)
  have hp := tendsto_crossoverScalarAR_pinned_covariance hδ hδ' h₀ h₀' q hq hBulk l hl
  constructor
  · have ht := hp.1.add hc
    rw [add_zero] at ht
    refine ht.congr fun n ↦ ?_
    rw [crossoverScalarFilterVariance_pinned (Nat.succ_pos (l n))]
    exact sub_add_cancel _ _
  · have ht := hp.2.add hc
    rw [add_zero] at ht
    refine ht.congr fun n ↦ ?_
    rw [crossoverScalarFilterAdjacentCovariance_pinned (Nat.succ_pos (l n))]
    exact sub_add_cancel _ _

end NHBandPoisson
