module

public import PeriodicBands.CompletionDenseBlockGeometry

/-! # Every prescribed diagonal block of the actual completion has uniformly positive variance on the complete square -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

theorem ordered_completion_diagonal_variance_lower {w n m r A : ℕ} (hw : 0 < w)
    (hA : 0 < A) (hSize : m + r = 2 * w) (hM : n ≤ A * m) (hR : n ≤ A * r)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) {ell : ℝ} (hθ : ∀ i j, ell ^ 2 ≤ θ i j ^ 2) :
    ∀ k : ℕ, ∀ hk : k < A + 2, ∀ i j : Fin (completionBlockWidth n m r A k),
      min 1 (ell ^ 2) / (2 * w + 1 : ℝ) ≤
        orderedCompletionVariance hSize θ
          (completionBlockEquiv hA hSize (variableBlockInclusion _ (A + 2) k hk i))
          (completionBlockEquiv hA hSize (variableBlockInclusion _ (A + 2) k hk j)) := by
  intro k hk i j
  have hBoundary : min 1 (ell ^ 2) / (2 * w + 1 : ℝ) ≤ (2 * w : ℝ)⁻¹ := by
    calc
      _ ≤ 1 / (2 * w + 1 : ℝ) := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ 1 / (2 * w : ℝ) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      _ = _ := one_div _
  by_cases h0 : k = 0
  · subst k
    rw [ordered_completion_variance_left hSize θ]
    · exact hBoundary
    · rw [completion_block_left_coordinate]
      have h := i.isLt
      simpa only [completion_block_width_left] using h
    · rw [completion_block_left_coordinate]
      have h : j.val < m := by simpa only [completion_block_width_left] using j.isLt
      omega
  · by_cases hLast : k = A + 1
    · subst k
      rw [ordered_completion_variance_right hSize θ]
      · exact hBoundary
      · rw [completion_block_right_coordinate]
        omega
      · rw [completion_block_right_coordinate]
        omega
    · obtain ⟨a, rfl⟩ : ∃ a, k = a + 1 := ⟨k - 1, by omega⟩
      have ha : a < A := by omega
      have hWindow := completion_middle_square_window hA hSize hM hR ha i j
      dsimp only at hWindow
      rw [ordered_completion_variance_middle hSize θ _ _ hWindow.1 hWindow.2.1]
      exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (scalar_recurrence_noise_variance_band_lower θ hθ _ _ hWindow.2.2.1 hWindow.2.2.2)

end PeriodicBands
