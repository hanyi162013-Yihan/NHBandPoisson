module

public import PeriodicBands.CompletionRowOrder
public import PeriodicBands.OrderedCompletionShift

/-! # Exact ordered variance and shift entries on each physical row region -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem ordered_completion_left_variance {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (i : Fin m) (j : Fin (n + 2 * w)) :
    orderedCompletionVariance hSize θ (completionRowOrder hSize (Sum.inl i)) j =
      if j.val < 2 * w then (2 * w : ℝ)⁻¹ else 0 := by
  have hi : (completionRowOrder (n := n) hSize (Sum.inl i)).val < m := by
    rw [completion_row_order_left]
    exact i.isLt
  simp only [orderedCompletionVariance, dif_pos hi]

theorem ordered_completion_original_variance {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (i : Fin n) (j : Fin (n + 2 * w)) :
    orderedCompletionVariance hSize θ (completionRowOrder hSize (Sum.inr (Sum.inl i))) j = scalarRecurrenceNoiseVariance θ i j := by
  rw [ordered_completion_variance_middle hSize θ]
  · congr 1
    apply Fin.ext
    change (completionRowOrder hSize (Sum.inr (Sum.inl i))).val - m = i.val
    rw [completion_row_order_original]
    omega
  · rw [completion_row_order_original]
    omega
  · rw [completion_row_order_original]
    have hi := i.isLt
    omega

theorem ordered_completion_right_variance {w n m r : ℕ} (hSize : m + r = 2 * w)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) (i : Fin r) (j : Fin (n + 2 * w)) :
    orderedCompletionVariance hSize θ (completionRowOrder hSize (Sum.inr (Sum.inr i))) j =
      if n ≤ j.val then (2 * w : ℝ)⁻¹ else 0 := by
  have hiM : ¬(completionRowOrder (n := n) hSize (Sum.inr (Sum.inr i))).val < m := by
    rw [completion_row_order_right]
    omega
  have hiN : ¬(completionRowOrder (n := n) hSize (Sum.inr (Sum.inr i))).val < m + n := by
    rw [completion_row_order_right]
    omega
  simp only [orderedCompletionVariance, dif_neg hiM, dif_neg hiN]

theorem ordered_completion_left_shift {w n m r : ℕ} (hSize : m + r = 2 * w) (z : ℂ)
    (i : Fin m) (j : Fin (n + 2 * w)) : orderedCompletionShift hSize z (completionRowOrder hSize (Sum.inl i)) j = 0 := by
  rw [ordered_completion_shift_entry, completion_row_order_left]
  exact if_neg (by have hi := i.isLt; omega)

theorem ordered_completion_original_shift {w n m r : ℕ} (hSize : m + r = 2 * w) (z : ℂ)
    (i : Fin n) (j : Fin (n + 2 * w)) :
    orderedCompletionShift hSize z (completionRowOrder hSize (Sum.inr (Sum.inl i))) j =
      if j.val = i.val + w then -z else 0 := by
  rw [ordered_completion_shift_entry, completion_row_order_original,
    if_pos (by have hi := i.isLt; omega : m ≤ m + i.val ∧ m + i.val < m + n), Nat.add_sub_cancel_left]

theorem ordered_completion_right_shift {w n m r : ℕ} (hSize : m + r = 2 * w) (z : ℂ)
    (i : Fin r) (j : Fin (n + 2 * w)) : orderedCompletionShift hSize z (completionRowOrder hSize (Sum.inr (Sum.inr i))) j = 0 := by
  rw [ordered_completion_shift_entry, completion_row_order_right]
  exact if_neg (by omega)

end PeriodicBands
