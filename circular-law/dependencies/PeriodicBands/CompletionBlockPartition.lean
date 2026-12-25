module

public import PeriodicBands.CompletionFixedTileCount

/-! # The ordered Gaussian completion has two boundary blocks and one fixed family of balanced consecutive interior blocks -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def completionBlockWidth (n m r A k : ℕ) : ℕ :=
  if k = 0 then m else if k = A + 1 then r else balancedBlockWidth n A (k - 1)

theorem completion_block_width_left (n m r A : ℕ) : completionBlockWidth n m r A 0 = m := by
  simp [completionBlockWidth]

theorem completion_block_width_right (n m r A : ℕ) : completionBlockWidth n m r A (A + 1) = r := by
  simp [completionBlockWidth]

theorem completion_block_width_interior {n m r A k : ℕ} (hk : k < A) :
    completionBlockWidth n m r A (k + 1) = balancedBlockWidth n A k := by
  simp [completionBlockWidth, Nat.ne_of_lt hk]

theorem completion_block_prefix_dimension {n m r A t : ℕ} (ht : t ≤ A) :
    variableBlockDimension (completionBlockWidth n m r A) (t + 1) =
      m + variableBlockDimension (balancedBlockWidth n A) t := by
  induction t with
  | zero => simp [variableBlockDimension, completionBlockWidth]
  | succ t ih =>
    rw [variableBlockDimension, ih (by omega), completion_block_width_interior (by omega), variableBlockDimension]
    omega

theorem completion_block_dimension {n m r A : ℕ} (hA : 0 < A) :
    variableBlockDimension (completionBlockWidth n m r A) (A + 2) = m + n + r := by
  change variableBlockDimension (completionBlockWidth n m r A) ((A + 1) + 1) = _
  rw [variableBlockDimension, completion_block_prefix_dimension le_rfl, completion_block_width_right,
    balancedBlockDimension_eq n A hA]

theorem completion_block_dimension_recurrence {n d m r A : ℕ} (hA : 0 < A) (hSize : m + r = d) :
    variableBlockDimension (completionBlockWidth n m r A) (A + 2) = n + d := by
  rw [completion_block_dimension hA]
  omega

end PeriodicBands
