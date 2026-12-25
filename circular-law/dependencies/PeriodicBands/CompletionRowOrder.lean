module

public import PeriodicBands.OrderedCompletionVariance
public import PeriodicBands.StandardGaussianRealEntry

/-! # The exact left-boundary, original-row, right-boundary ordering and its actual row-law tags -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def completionRowOrder {n d m r : ℕ} (hSize : m + r = d) :
    (Fin m ⊕ (Fin n ⊕ Fin r)) ≃ Fin (n + d) :=
  ((Equiv.refl (Fin m)).sumCongr finSumFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega : m + (n + r) = n + d)))

theorem completion_row_order_left {n d m r : ℕ} (hSize : m + r = d) (i : Fin m) :
    (completionRowOrder (n := n) hSize (Sum.inl i)).val = i.val := by
  rfl

theorem completion_row_order_original {n d m r : ℕ} (hSize : m + r = d) (i : Fin n) :
    (completionRowOrder hSize (Sum.inr (Sum.inl i))).val = m + i.val := by
  rfl

theorem completion_row_order_right {n d m r : ℕ} (hSize : m + r = d) (i : Fin r) :
    (completionRowOrder (n := n) hSize (Sum.inr (Sum.inr i))).val = m + n + i.val := by
  change m + (n + i.val) = m + n + i.val
  omega

def orderedCompletionEntryLaw {w n m r : ℕ} (hSize : m + r = 2 * w) (L : RealEntryLaw)
    (i : Fin (n + 2 * w)) : RealEntryLaw :=
  if m ≤ i.val ∧ i.val < m + n then L else standardGaussianRealEntryLaw

theorem ordered_completion_entry_law_left {w n m r : ℕ} (hSize : m + r = 2 * w) (L : RealEntryLaw) (i : Fin m) :
    orderedCompletionEntryLaw (n := n) hSize L (completionRowOrder hSize (Sum.inl i)) = standardGaussianRealEntryLaw := by
  unfold orderedCompletionEntryLaw
  rw [completion_row_order_left]
  exact if_neg (by have hi := i.isLt; omega)

theorem ordered_completion_entry_law_original {w n m r : ℕ} (hSize : m + r = 2 * w) (L : RealEntryLaw) (i : Fin n) :
    orderedCompletionEntryLaw hSize L (completionRowOrder hSize (Sum.inr (Sum.inl i))) = L := by
  unfold orderedCompletionEntryLaw
  rw [completion_row_order_original]
  exact if_pos (by have hi := i.isLt; omega)

theorem ordered_completion_entry_law_right {w n m r : ℕ} (hSize : m + r = 2 * w) (L : RealEntryLaw) (i : Fin r) :
    orderedCompletionEntryLaw (n := n) hSize L (completionRowOrder hSize (Sum.inr (Sum.inr i))) = standardGaussianRealEntryLaw := by
  unfold orderedCompletionEntryLaw
  rw [completion_row_order_right]
  exact if_neg (by omega)

end PeriodicBands
