module

public import PeriodicBands.OrderedCompletionVariance

/-! # Every completion entry has variance at most (1+C0)/d under the original entry bound C0/b -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem ordered_completion_variance_entry_upper {w n m r : ℕ} (hw : 0 < w)
    (hSize : m + r = 2 * w) (θ : Fin n → Fin (2 * w + 1) → ℝ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : ∀ i j, θ i j ^ 2 ≤ C₀) (i j : Fin (n + 2 * w)) :
    orderedCompletionVariance hSize θ i j ≤ (1 + C₀) / (2 * w : ℝ) := by
  have hd : 0 < (2 * w : ℝ) := by positivity
  have hBoundary : (2 * w : ℝ)⁻¹ ≤ (1 + C₀) / (2 * w : ℝ) := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hZero : 0 ≤ (1 + C₀) / (2 * w : ℝ) := by positivity
  unfold orderedCompletionVariance
  split_ifs
  · exact hBoundary
  · exact hZero
  · apply (scalar_recurrence_noise_variance_entry_upper θ hC₀ hθ _ _).trans
    exact (div_le_div_of_nonneg_left hC₀ hd (by linarith)).trans
      (div_le_div_of_nonneg_right (by linarith) hd.le)
  · exact hBoundary
  · exact hZero

theorem ordered_completion_scaled_variance_upper {w n m r L : ℕ} (hw : 0 < w)
    (hSize : m + r = 2 * w) (hLength : n ≤ L * (2 * w))
    (θ : Fin n → Fin (2 * w + 1) → ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : ∀ i j, θ i j ^ 2 ≤ C₀)
    (i j : Fin (n + 2 * w)) :
    (n + 2 * w : ℕ) * orderedCompletionVariance hSize θ i j ≤ ((L : ℝ) + 1) * (1 + C₀) := by
  have hd : 0 < (2 * w : ℝ) := by positivity
  have hM : ((n + 2 * w : ℕ) : ℝ) ≤ ((L : ℝ) + 1) * (2 * w : ℝ) := by
    have h : (n : ℝ) ≤ (L : ℝ) * (2 * w : ℕ) := by exact_mod_cast hLength
    push_cast at h ⊢
    nlinarith
  calc
    _ ≤ (n + 2 * w : ℕ) * ((1 + C₀) / (2 * w : ℝ)) :=
      mul_le_mul_of_nonneg_left (ordered_completion_variance_entry_upper hw hSize θ hC₀ hθ i j) (Nat.cast_nonneg _)
    _ ≤ (((L : ℝ) + 1) * (2 * w : ℝ)) * ((1 + C₀) / (2 * w : ℝ)) :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    _ = _ := by field_simp

end PeriodicBands
