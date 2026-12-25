module

public import PeriodicBands.ScalarRecurrenceWeightedRow
public import PeriodicBands.ExponentialRowSum

/-! # Explicit uniformly small exponentially tilted recurrence row sums -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem scalar_recurrence_tilted_row_sum {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ) (a : ℝ) (i : Fin n) :
    (∑ p, scalarRecurrenceSecondMomentProfile θ z i p *
      Real.exp (-a * ((i.val : ℝ) + (2 * w : ℕ) - p.val) / (2 * w + 1 : ℕ))) =
      (∑ k, θ i k ^ 2 / (2 * w + 1 : ℝ) *
        Real.exp (-a * ((2 * w : ℕ) - (k.val : ℝ)) / (2 * w + 1 : ℕ))) +
      ‖z‖ ^ 2 * Real.exp (-a * w / (2 * w + 1 : ℕ)) := by
  rw [scalar_recurrence_profile_weighted_row_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    apply congrArg Real.exp
    change -a * ((i.val : ℝ) + (2 * w : ℕ) - (i.val + k.val : ℕ)) / (2 * w + 1 : ℕ) = _
    push_cast
    ring
  · congr 1
    apply congrArg Real.exp
    change -a * ((i.val : ℝ) + (2 * w : ℕ) - (i.val + w : ℕ)) / (2 * w + 1 : ℕ) = _
    push_cast
    ring

theorem scalar_recurrence_tilted_row_bound {w n : ℕ}
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ)
    {a U R : ℝ} (ha : 0 < a) (hθ : ∀ i k, θ i k ^ 2 ≤ U ^ 2) (hz : ‖z‖ ≤ R) (i : Fin n) :
    (∑ p, scalarRecurrenceSecondMomentProfile θ z i p *
      Real.exp (-a * ((i.val : ℝ) + (2 * w : ℕ) - p.val) / (2 * w + 1 : ℕ))) ≤
      U ^ 2 * Real.exp (a / (2 * w + 1 : ℕ)) / a + R ^ 2 * Real.exp (-a * w / (2 * w + 1 : ℕ)) := by
  classical
  rw [scalar_recurrence_tilted_row_sum]
  have hReverse : (∑ k : Fin (2 * w + 1), Real.exp (-a * ((2 * w : ℕ) - (k.val : ℝ)) / (2 * w + 1 : ℕ))) =
      ∑ k : Fin (2 * w + 1), Real.exp (-a * k.val / (2 * w + 1 : ℕ)) := by
    apply Fintype.sum_equiv Fin.revPerm
    intro k
    change Real.exp (-a * ((2 * w : ℕ) - (k.val : ℝ)) / (2 * w + 1 : ℕ)) =
      Real.exp (-a * ((Fin.rev k).val : ℝ) / (2 * w + 1 : ℕ))
    have hk : k.val ≤ 2 * w := by have := k.isLt; omega
    rw [show (Fin.rev k).val = 2 * w - k.val by rw [Fin.val_rev]; omega, Nat.cast_sub hk]
  have hNoise : (∑ k, θ i k ^ 2 / (2 * w + 1 : ℝ) *
        Real.exp (-a * ((2 * w : ℕ) - (k.val : ℝ)) / (2 * w + 1 : ℕ))) ≤
      U ^ 2 * Real.exp (a / (2 * w + 1 : ℕ)) / a := by
    calc
      _ ≤ ∑ k : Fin (2 * w + 1), U ^ 2 / (2 * w + 1 : ℝ) *
          Real.exp (-a * ((2 * w : ℕ) - (k.val : ℝ)) / (2 * w + 1 : ℕ)) := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hθ i k) (by positivity)) (Real.exp_pos _).le
      _ = U ^ 2 * (((2 * w + 1 : ℕ) : ℝ)⁻¹ *
          ∑ k : Fin (2 * w + 1), Real.exp (-a * k.val / (2 * w + 1 : ℕ))) := by
        rw [← Finset.mul_sum, hReverse]
        norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (finite_exponential_average_bound ha (by omega : 0 < 2 * w + 1)) (sq_nonneg U)
        simpa only [mul_div_assoc] using h
  exact add_le_add hNoise (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz 2) (Real.exp_pos _).le)

theorem scalar_recurrence_tilted_row_uniform_bound {w n : ℕ} (hw : 0 < w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (z : ℂ)
    {a U R : ℝ} (ha : 0 < a) (hBand : a ≤ (2 * w + 1 : ℕ))
    (hθ : ∀ i k, θ i k ^ 2 ≤ U ^ 2) (hz : ‖z‖ ≤ R) (i : Fin n) :
    (∑ p, scalarRecurrenceSecondMomentProfile θ z i p *
      Real.exp (-a * ((i.val : ℝ) + (2 * w : ℕ) - p.val) / (2 * w + 1 : ℕ))) ≤
      U ^ 2 * Real.exp 1 / a + R ^ 2 * Real.exp (-a / 3) := by
  have hB : (0 : ℝ) < (2 * w + 1 : ℕ) := by positivity
  have hExp : Real.exp (a / (2 * w + 1 : ℕ)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_iff₀ hB).mpr (by simpa only [one_mul] using hBand))
  have hW : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hCenter : Real.exp (-a * w / (2 * w + 1 : ℕ)) ≤ Real.exp (-a / 3) := by
    apply Real.exp_le_exp.mpr
    apply (div_le_iff₀ hB).mpr
    norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left hW ha.le]
  exact (scalar_recurrence_tilted_row_bound θ z ha hθ hz i).trans
    (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hExp (sq_nonneg U)) ha.le)
      (mul_le_mul_of_nonneg_left hCenter (sq_nonneg R)))

end PeriodicBands
