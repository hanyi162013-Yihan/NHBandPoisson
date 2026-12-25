module

public import PeriodicBands.OrderedCompletionDiagonalLower
public import PeriodicBands.OrderedCompletionVarianceUpper
public import PeriodicBands.ProfileBlockAssembly

/-! # The actual completion's complete diagonal squares have uniformly comparable ambient-normalized weights -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

def completionAmbientLower (ell : ℝ) : ℝ := Real.sqrt (min 1 (ell ^ 2))
def completionAmbientUpper (L : ℕ) (C₀ : ℝ) : ℝ := Real.sqrt (((L : ℝ) + 1) * (1 + C₀))

theorem completion_ambient_lower_pos {ell : ℝ} (hell : 0 < ell) : 0 < completionAmbientLower ell :=
  Real.sqrt_pos.mpr (lt_min zero_lt_one (sq_pos_of_pos hell))

theorem completion_ambient_upper_pos (L : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : 0 < completionAmbientUpper L C₀ := by
  unfold completionAmbientUpper
  positivity

theorem ordered_completion_ambient_weight_upper {w n m r L : ℕ} (hw : 0 < w)
    (hSize : m + r = 2 * w) (hLength : n ≤ L * (2 * w))
    (θ : Fin n → Fin (2 * w + 1) → ℝ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hθ : ∀ i j, θ i j ^ 2 ≤ C₀)
    (i j : Fin (n + 2 * w)) :
    profileAmbientWeights (orderedCompletionVariance hSize θ) i j ≤ completionAmbientUpper L C₀ := by
  unfold profileAmbientWeights completionAmbientUpper
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (ordered_completion_scaled_variance_upper hw hSize hLength θ hC₀ hθ i j)

theorem ordered_completion_diagonal_ambient_lower {w n m r A : ℕ} (hw : 0 < w) (hn : 0 < n)
    (hA : 0 < A) (hSize : m + r = 2 * w) (hM : n ≤ A * m) (hR : n ≤ A * r)
    (θ : Fin n → Fin (2 * w + 1) → ℝ) {ell : ℝ} (hθ : ∀ i j, ell ^ 2 ≤ θ i j ^ 2) :
    ∀ k : ℕ, ∀ hk : k < A + 2, ∀ i j : Fin (completionBlockWidth n m r A k),
      completionAmbientLower ell ≤ profileAmbientWeights (orderedCompletionVariance hSize θ)
        (completionBlockEquiv hA hSize (variableBlockInclusion _ (A + 2) k hk i))
        (completionBlockEquiv hA hSize (variableBlockInclusion _ (A + 2) k hk j)) := by
  intro k hk i j
  let row := completionBlockEquiv hA hSize (variableBlockInclusion (completionBlockWidth n m r A) (A + 2) k hk i)
  let col := completionBlockEquiv hA hSize (variableBlockInclusion (completionBlockWidth n m r A) (A + 2) k hk j)
  have hLower := ordered_completion_diagonal_variance_lower hw hA hSize hM hR θ hθ k hk i j
  have hMdim : (2 * w + 1 : ℝ) ≤ ((n + 2 * w : ℕ) : ℝ) := by
    have h : 1 ≤ n := hn
    exact_mod_cast (show 2 * w + 1 ≤ n + 2 * w by omega)
  have hSmall : 0 ≤ min 1 (ell ^ 2) := le_min zero_le_one (sq_nonneg ell)
  have hDen : 0 < (2 * w + 1 : ℝ) := by positivity
  have hScale : min 1 (ell ^ 2) ≤ ((n + 2 * w : ℕ) : ℝ) * (min 1 (ell ^ 2) / (2 * w + 1 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left hMdim hSmall
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hDen).2
    nlinarith
  unfold profileAmbientWeights completionAmbientLower
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  exact Real.sqrt_le_sqrt (hScale.trans (mul_le_mul_of_nonneg_left hLower (Nat.cast_nonneg _)))

end PeriodicBands
