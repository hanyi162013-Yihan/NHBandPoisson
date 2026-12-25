module

public import PeriodicBands.CompletionBlockCoordinates
public import PeriodicBands.OrderedCompletionVariance

/-! # Every interior diagonal square of the ordered completion lies inside the actual recurrence window -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem completion_middle_square_window {n d m r A k : ℕ}
    (hA : 0 < A) (hSize : m + r = d) (hM : n ≤ A * m) (hR : n ≤ A * r) (hk : k < A)
    (i j : Fin (completionBlockWidth n m r A (k + 1))) :
    let e := completionBlockEquiv (n := n) hA hSize
    let v := completionBlockWidth n m r A
    let row := (e (variableBlockInclusion v (A + 2) (k + 1) (by omega) i)).val
    let col := (e (variableBlockInclusion v (A + 2) (k + 1) (by omega) j)).val
    m ≤ row ∧ row < m + n ∧ row - m ≤ col ∧ col ≤ row - m + d := by
  dsimp only
  rw [completion_block_middle_coordinate hA hSize hk, completion_block_middle_coordinate hA hSize hk]
  have hi : i.val < balancedBlockWidth n A k := by simpa only [completion_block_width_interior hk] using i.isLt
  have hj : j.val < balancedBlockWidth n A k := by simpa only [completion_block_width_interior hk] using j.isLt
  have hRowLt : variableBlockDimension (balancedBlockWidth n A) k + i.val < n := by
    have h := (consecutiveBlockEquivFin (balancedBlockWidth n A) A n (balancedBlockDimension_eq n A hA)
      (variableBlockInclusion (balancedBlockWidth n A) A k hk ⟨i.val, hi⟩)).isLt
    rwa [consecutiveBlockEquivFin_inclusion_val] at h
  have hWindow := recurrence_dense_tile_window hSize
    ((balancedBlockWidth_le_band hA hM k).trans (Nat.le_succ m))
    ((balancedBlockWidth_le_band hA hR k).trans (Nat.le_succ r))
    (a := variableBlockDimension (balancedBlockWidth n A) k) (⟨i.val, hi⟩ : Fin (balancedBlockWidth n A k))
    (⟨j.val, hj⟩ : Fin (balancedBlockWidth n A k))
  dsimp only at hWindow
  omega

end PeriodicBands
