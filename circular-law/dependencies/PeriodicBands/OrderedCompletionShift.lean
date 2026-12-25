module

public import PeriodicBands.OrderedCompletionVariance
public import PeriodicBands.MatchingMaskOperatorNorm

/-! # The literal completion mean is an actual partial matching shift, so its operator norm is at most abs(z) -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def orderedCompletionRowLabels {w n m r : ℕ} (hSize : m + r = 2 * w)
    (i : Fin (n + 2 * w)) : Fin (n + 2 * w) ⊕ Fin (n + 2 * w) :=
  if h : m ≤ i.val ∧ i.val < m + n then Sum.inl ⟨i.val - m + w, by omega⟩ else Sum.inr i

theorem ordered_completion_row_labels_injective {w n m r : ℕ} (hSize : m + r = 2 * w) :
    Function.Injective (orderedCompletionRowLabels (n := n) hSize) := by
  intro i j h
  by_cases hi : m ≤ i.val ∧ i.val < m + n
  · by_cases hj : m ≤ j.val ∧ j.val < m + n
    · simp only [orderedCompletionRowLabels, dif_pos hi, dif_pos hj, Sum.inl.injEq] at h
      have hv := congrArg (fun k : Fin (n + 2 * w) => k.val) h
      apply Fin.ext
      change i.val - m + w = j.val - m + w at hv
      omega
    · simp only [orderedCompletionRowLabels, dif_pos hi, dif_neg hj, Sum.inl_ne_inr] at h
  · by_cases hj : m ≤ j.val ∧ j.val < m + n
    · simp only [orderedCompletionRowLabels, dif_neg hi, dif_pos hj, Sum.inr_ne_inl] at h
    · simpa only [orderedCompletionRowLabels, dif_neg hi, dif_neg hj, Sum.inr.injEq] using h

def orderedCompletionShift {w n m r : ℕ} (hSize : m + r = 2 * w) (z : ℂ) :
    Matrix (Fin (n + 2 * w)) (Fin (n + 2 * w)) ℂ :=
  matchingGaussianShift (orderedCompletionRowLabels hSize) (Sum.inl : Fin (n + 2 * w) → Fin (n + 2 * w) ⊕ Fin (n + 2 * w)) z

theorem ordered_completion_shift_operator_norm {w n m r : ℕ} (hSize : m + r = 2 * w) (z : ℂ) :
    ‖orderedCompletionShift (n := n) hSize z‖ ≤ ‖z‖ :=
  matching_gaussian_shift_operator_norm _ _ (ordered_completion_row_labels_injective hSize) Sum.inl_injective z

theorem ordered_completion_shift_entry {w n m r : ℕ} (hSize : m + r = 2 * w) (z : ℂ)
    (i j : Fin (n + 2 * w)) :
    orderedCompletionShift hSize z i j =
      if m ≤ i.val ∧ i.val < m + n then if j.val = i.val - m + w then -z else 0 else 0 := by
  by_cases hMid : m ≤ i.val ∧ i.val < m + n
  · simp [orderedCompletionShift, matchingGaussianShift, orderedCompletionRowLabels, hMid, Fin.ext_iff, eq_comm]
  · simp [orderedCompletionShift, matchingGaussianShift, orderedCompletionRowLabels, hMid]

end PeriodicBands
