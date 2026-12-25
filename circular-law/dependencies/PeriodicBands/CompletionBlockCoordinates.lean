module

public import PeriodicBands.CompletionBlockPartition

/-! # The literal completion's diagonal blocks occupy the left boundary, shifted original intervals, and right boundary in physical order -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

def completionBlockEquiv {n d m r A : ℕ} (hA : 0 < A) (hSize : m + r = d) :
    VariableBlockIndex (completionBlockWidth n m r A) (A + 2) ≃ Fin (n + d) :=
  consecutiveBlockEquivFin _ _ _ (completion_block_dimension_recurrence hA hSize)

theorem completion_block_left_coordinate {n d m r A : ℕ} (hA : 0 < A) (hSize : m + r = d)
    (i : Fin (completionBlockWidth n m r A 0)) :
    (completionBlockEquiv hA hSize
      (variableBlockInclusion (completionBlockWidth n m r A) (A + 2) 0 (by omega) i)).val = i.val := by
  rw [completionBlockEquiv, consecutiveBlockEquivFin_inclusion_val]
  simp only [variableBlockDimension, Nat.zero_add]

theorem completion_block_middle_coordinate {n d m r A k : ℕ} (hA : 0 < A) (hSize : m + r = d)
    (hk : k < A) (i : Fin (completionBlockWidth n m r A (k + 1))) :
    (completionBlockEquiv hA hSize
      (variableBlockInclusion (completionBlockWidth n m r A) (A + 2) (k + 1) (by omega) i)).val =
      m + variableBlockDimension (balancedBlockWidth n A) k + i.val := by
  rw [completionBlockEquiv, consecutiveBlockEquivFin_inclusion_val,
    completion_block_prefix_dimension (by omega : k ≤ A)]

theorem completion_block_right_coordinate {n d m r A : ℕ} (hA : 0 < A) (hSize : m + r = d)
    (i : Fin (completionBlockWidth n m r A (A + 1))) :
    (completionBlockEquiv hA hSize
      (variableBlockInclusion (completionBlockWidth n m r A) (A + 2) (A + 1) (by omega) i)).val = m + n + i.val := by
  rw [completionBlockEquiv, consecutiveBlockEquivFin_inclusion_val,
    completion_block_prefix_dimension le_rfl, balancedBlockDimension_eq n A hA]

theorem completion_block_aspect {n d m r A L : ℕ} {η : ℝ}
    (hA : 0 < A) (hLarge : A ≤ d) (hLowerLength : 2 * d ≤ n) (hUpperLength : n ≤ L * d)
    (hScale : (L : ℝ) + 1 ≤ η * A) (hM : η * d ≤ m) (hR : η * d ≤ r) :
    ∀ k < A + 2, n + d ≤ (4 * A) * completionBlockWidth n m r A k := by
  have hFit := fixed_completion_tiles_fit_bulk hUpperLength hScale hM hR
  intro k hk
  by_cases h0 : k = 0
  · subst k
    rw [completion_block_width_left]
    exact hFit.1.trans (Nat.mul_le_mul_right m (by omega : A ≤ 4 * A))
  · by_cases hLast : k = A + 1
    · subst k
      rw [completion_block_width_right]
      exact hFit.2.trans (Nat.mul_le_mul_right r (by omega : A ≤ 4 * A))
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      rw [completion_block_width_interior (by omega : j < A)]
      exact fixed_completion_interior_tile_aspect hA (by omega) (by omega) j

end PeriodicBands
