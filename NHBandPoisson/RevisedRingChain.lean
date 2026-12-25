module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Appendix C.6, Step 1. A telescoping proof of the two sharp bounds on
a chain Gram matrix. The signs of all the consecutive correlations may vary. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedRing

/-- Correlation between omissions at two positions of the free chain. -/
def chainCorr (r : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∏ k ∈ Ico (min i j) (max i j), r k

/-- Quadratic form of the normalized Gram matrix. -/
def chainGram (r x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range n, x i * x j * chainCorr r i j

private def frontier (r x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, x i * chainCorr r i n

theorem chainCorr_comm (r : ℕ → ℝ) (i j : ℕ) : chainCorr r i j = chainCorr r j i := by
  rw [chainCorr, chainCorr, min_comm, max_comm]

@[simp]
theorem chainCorr_self (r : ℕ → ℝ) (i : ℕ) : chainCorr r i i = 1 := by simp [chainCorr]

private theorem frontier_step (r x : ℕ → ℝ) (n : ℕ) :
    frontier r x (n + 1) = (frontier r x n + x n) * r n := by
  have h (i : ℕ) (hi : i ≤ n) : chainCorr r i (n+1) = chainCorr r i n * r n := by
    rw [chainCorr, min_eq_left (hi.trans (Nat.le_succ _)), max_eq_right (hi.trans (Nat.le_succ _)),
      chainCorr, min_eq_left hi, max_eq_right hi, prod_Ico_succ_top hi]
  rw [frontier, sum_range_succ, h n le_rfl, chainCorr_self, one_mul, frontier,
    add_mul, sum_mul]
  exact congrArg (· + x n * r n) (sum_congr rfl fun i hi ↦ by
    rw [h i (mem_range.mp hi).le, mul_assoc])

private theorem chainGram_step (r x : ℕ → ℝ) (n : ℕ) :
    chainGram r x (n + 1) = chainGram r x n + x n ^ 2 + 2 * x n * frontier r x n := by
  unfold chainGram
  rw [sum_range_succ]
  simp_rw [sum_range_succ]
  rw [sum_add_distrib, chainCorr_self, mul_one]
  have h₁ : (∑ i ∈ range n, x i * x n * chainCorr r i n) = x n * frontier r x n := by
    rw [frontier, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have h₂ : (∑ i ∈ range n, x n * x i * chainCorr r n i) = x n * frontier r x n := by
    rw [frontier, mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [chainCorr_comm, mul_assoc]
  rw [h₁, h₂]
  ring

private theorem chainGram_telescoping (r x : ℕ → ℝ) (n : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hr : ∀ i < n, |r i| ≤ ρ) :
    (1-ρ)*ρ*(∑ i ∈ range n, x i ^ 2) + (1+ρ)*(frontier r x n)^2 ≤
      (1+ρ)*ρ*chainGram r x n ∧
    (1-ρ)*ρ*chainGram r x n + (1-ρ)*(frontier r x n)^2 ≤
      (1+ρ)*ρ*(∑ i ∈ range n, x i ^ 2) := by
  induction n with
  | zero => simp [frontier, chainGram]
  | succ n ih =>
    obtain ⟨hl,hu⟩ := ih fun i hi ↦ hr _ (Nat.lt_succ_of_lt hi)
    have hsq : ((frontier r x n + x n)*r n)^2 ≤ ((frontier r x n + x n)*ρ)^2 := by
      rw [mul_pow, mul_pow]
      exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hr _ (Nat.lt_succ_self _)).trans
        (le_abs_self _))) (sq_nonneg _)
    have hm := sub_nonneg.mpr hρ'.le
    have hp := add_nonneg zero_le_one hρ.le
    rw [chainGram_step, frontier_step, sum_range_succ]
    constructor
    · linarith only [hl, mul_le_mul_of_nonneg_left hsq hp,
        mul_nonneg hm (sq_nonneg (ρ*x n + (1+ρ)*frontier r x n))]
    · linarith only [hu, mul_le_mul_of_nonneg_left hsq hm,
        mul_nonneg hp (sq_nonneg (ρ*x n - (1-ρ)*frontier r x n))]

/-- The bound requires no lower bound on individual variances. A zero variance
is absorbed into the corresponding coordinate of `x`. -/
theorem chainGram_bounds (r x : ℕ → ℝ) (n : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hr : ∀ i, i+1 < n → |r i| ≤ ρ) :
    (1-ρ)*(∑ i ∈ range n, x i ^ 2) ≤ (1+ρ)*chainGram r x n ∧
    (1-ρ)*chainGram r x n ≤ (1+ρ)*(∑ i ∈ range n, x i ^ 2) := by
  let s := fun i ↦ if i+1 < n then r i else (0:ℝ)
  have hs (i : ℕ) (_ : i < n) : |s i| ≤ ρ := by
    unfold s
    split
    · exact hr i ‹_›
    · rw [abs_zero]; exact hρ.le
  have he : chainGram s x n = chainGram r x n := by
    refine sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ congrArg (x i * x j * ·) ?_
    refine prod_congr rfl fun k hk ↦ ?_
    have h := (mem_Ico.mp hk).2
    exact ite_eq_left ((Nat.succ_le_of_lt h).trans_lt (max_lt (mem_range.mp hi) (mem_range.mp hj)))
  obtain ⟨hl,hu⟩ := chainGram_telescoping s x n hρ hρ' hs
  rw [he] at hl hu
  constructor
  · apply (mul_le_mul_iff_right₀ hρ).mp
    linarith only [hl, mul_nonneg (add_nonneg zero_le_one hρ.le) (sq_nonneg (frontier s x n))]
  · apply (mul_le_mul_iff_right₀ hρ).mp
    linarith only [hu, mul_nonneg (sub_nonneg.mpr hρ'.le) (sq_nonneg (frontier s x n))]

theorem chainGram_compare (r s x : ℕ → ℝ) (n : ℕ) {ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hr : ∀ i, i+1 < n → |r i| ≤ ρ) (hs : ∀ i, i+1 < n → |s i| ≤ ρ) :
    chainGram r x n ≤ ((1+ρ)/(1-ρ))^2 * chainGram s x n := by
  have h₁ := (chainGram_bounds r x n hρ hρ' hr).2
  have h₂ := (chainGram_bounds s x n hρ hρ' hs).1
  have hm := sub_pos.mpr hρ'
  have hp := add_nonneg zero_le_one hρ.le
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hm _)]
  linarith only [mul_le_mul_of_nonneg_left h₁ hm.le, mul_le_mul_of_nonneg_left h₂ hp]

end NHBandPoisson.RevisedRing
