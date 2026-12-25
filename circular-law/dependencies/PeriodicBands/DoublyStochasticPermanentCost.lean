module

public import EllipticLaw.Appendix.FactorialPermanentCapacity
public import PeriodicBands.ChronologicalLogCost
public import PeriodicBands.NormalizedAddedPermanent

/-! # Every doubly stochastic profile has a linear permanent logarithmic cost -/

@[expose] public section
noncomputable section
open Matrix EllipticLaw
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

theorem doubly_stochastic_permanent_log_cost {N : ℕ} (hN : 0 < N)
    (S : Matrix (Fin N) (Fin N) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hRow : ∀ i, (∑ j, S i j) = 1) (hCol : ∀ j, (∑ i, S i j) = 1) :
    0 < S.permanent ∧ -Real.log S.permanent ≤ N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hFact : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hRatio : (0 : ℝ) < (N.factorial : ℝ) / (N : ℝ) ^ N := div_pos hFact (pow_pos hN' N)
  have hLower := doubly_stochastic_permanent_vanDerWaerden S hS hRow hCol
  simp only [Fintype.card_fin] at hLower
  have hPositive : 0 < S.permanent := hRatio.trans_le hLower
  have hLog := Real.log_le_log hRatio hLower
  rw [Real.log_div hFact.ne' (pow_pos hN' N).ne', Real.log_pow] at hLog
  exact ⟨hPositive, by linarith [log_factorial_lower_from_exponential_series N]⟩

theorem normalized_doubly_stochastic_permanent_log_cost {N : ℕ} (hN : 0 < N)
    (S : Matrix (Fin N) (Fin N) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    (hRow : ∀ i, (∑ j, S i j) = 1) (hCol : ∀ j, (∑ i, S i j) = 1)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    0 < (normalizedAddedProfile S 1 τ).permanent ∧
      -Real.log (normalizedAddedProfile S 1 τ).permanent ≤ N := by
  have hOne : 0 < 1 + τ := by linarith
  apply doubly_stochastic_permanent_log_cost hN
  · intro i j
    exact mul_nonneg (inv_nonneg.mpr hOne.le)
      (add_nonneg (hS i j) (mul_nonneg hτ (by simp only [Matrix.one_apply]; split_ifs <;> norm_num)))
  · intro i
    change (∑ j, (1 + τ)⁻¹ * (S i j + τ * (if i = j then 1 else 0))) = 1
    simp [← Finset.mul_sum, Finset.sum_add_distrib, hRow, hOne.ne']
  · intro j
    change (∑ i, (1 + τ)⁻¹ * (S i j + τ * (if i = j then 1 else 0))) = 1
    simp [← Finset.mul_sum, Finset.sum_add_distrib, hCol, hOne.ne']

end PeriodicBands
