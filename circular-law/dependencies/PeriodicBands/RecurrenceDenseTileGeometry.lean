module

public import PeriodicBands.ConsecutiveBlockPartition
public import PeriodicBands.SortedBandMatching

/-! # Recurrence tiles shifted by d-r are complete: the same elementary geometry supports the completion diagonal squares and interior permanent entropy -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem recurrence_dense_tile_window {d m r a ell : ℕ} (hSize : m + r = d)
    (hM : ell ≤ m + 1) (hR : ell ≤ r + 1) (i j : Fin ell) :
    a + i.val ≤ a + j.val + m ∧ a + j.val + m ≤ a + i.val + d := by
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem balanced_recurrence_diagonal_square_complete {n d m r A : ℕ}
    (hA : 0 < A) (hSize : m + r = d)
    (hNM : n ≤ A * m) (hNR : n ≤ A * r)
    (k : ℕ) (hk : k < A)
    (i j : Fin (balancedBlockWidth n A k)) :
    let v := balancedBlockWidth n A
    let e := consecutiveBlockEquivFin v A n (balancedBlockDimension_eq n A hA)
    let row := (e (variableBlockInclusion v A k hk i)).val
    let col := (e (variableBlockInclusion v A k hk j)).val + m
    row ≤ col ∧ col ≤ row + d := by
  dsimp only
  rw [consecutiveBlockEquivFin_inclusion_val, consecutiveBlockEquivFin_inclusion_val]
  exact recurrence_dense_tile_window hSize
    ((balancedBlockWidth_le_band hA hNM k).trans (Nat.le_succ m))
    ((balancedBlockWidth_le_band hA hNR k).trans (Nat.le_succ r)) i j

end PeriodicBands
