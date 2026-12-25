module

public import PeriodicBands.ConsecutiveBlockPartition
public import PeriodicBands.ProfileBlockAssembly

/-! # Complete comparable bands supply the fixed family of C.10 squares -/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 300000

theorem comparable_band_entry_ambient_weight_bounds {M W A : ℕ}
    (hSize : 2 * W + 1 ≤ M) (hAspect : M ≤ A * W)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {c C : ℝ} (i j : Fin M)
    (hLower : c / (2 * W + 1 : ℕ) ≤ S i j) (hUpper : S i j ≤ C / (2 * W + 1 : ℕ)) :
    profileAmbientWeights S i j ∈ Set.Icc (Real.sqrt c) (Real.sqrt ((A : ℝ) * C)) := by
  have hb : (0 : ℝ) < (2 * W + 1 : ℕ) := by positivity
  have hLo := (div_le_iff₀ hb).mp hLower
  have hHi := (le_div_iff₀ hb).mp hUpper
  have hMN : ((2 * W + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hSize
  have hMA : (M : ℝ) ≤ (A : ℝ) * (2 * W + 1 : ℕ) := by
    exact_mod_cast hAspect.trans (Nat.mul_le_mul_left A (show W ≤ 2 * W + 1 by omega))
  have hLow : c ≤ (M : ℝ) * S i j :=
    hLo.trans (by simpa only [mul_comm] using! mul_le_mul_of_nonneg_right hMN (hS i j))
  have hHigh : (M : ℝ) * S i j ≤ (A : ℝ) * C := by
    calc
      _ ≤ ((A : ℝ) * (2 * W + 1 : ℕ)) * S i j := mul_le_mul_of_nonneg_right hMA (hS i j)
      _ = (A : ℝ) * (S i j * (2 * W + 1 : ℕ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hHi (Nat.cast_nonneg A)
  have hEq : profileAmbientWeights S i j = Real.sqrt ((M : ℝ) * S i j) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg M)]
    rfl
  rw [hEq]
  exact ⟨Real.sqrt_le_sqrt hLow, Real.sqrt_le_sqrt hHigh⟩

theorem balanced_band_diagonal_weights_comparable {M W A : ℕ} (hA : 0 < A)
    (hSize : 2 * W + 1 ≤ M) (hAspect : M ≤ A * W)
    (S : Matrix (Fin M) (Fin M) ℝ) (hS : ∀ i j, 0 ≤ S i j)
    {c C : ℝ} (hLower : ∀ i j, Nat.dist i.val j.val ≤ W → c / (2 * W + 1 : ℕ) ≤ S i j)
    (hUpper : ∀ i j, S i j ≤ C / (2 * W + 1 : ℕ))
    (k : ℕ) (hk : k < A) (i j : Fin (balancedBlockWidth M A k)) :
    let v := balancedBlockWidth M A
    let e := consecutiveBlockEquivFin v A M (balancedBlockDimension_eq M A hA)
    profileAmbientWeights S (e (variableBlockInclusion v A k hk i)) (e (variableBlockInclusion v A k hk j)) ∈
      Set.Icc (Real.sqrt c) (Real.sqrt ((A : ℝ) * C)) := by
  intro v e
  have hNear : Nat.dist (e (variableBlockInclusion v A k hk i)).val
      (e (variableBlockInclusion v A k hk j)).val ≤ W :=
    (consecutive_block_internal_distance v A (balancedBlockDimension_eq M A hA) k hk i j).le.trans
      (balancedBlockWidth_le_band hA hAspect k)
  exact comparable_band_entry_ambient_weight_bounds hSize hAspect S hS _ _ (hLower _ _ hNear) (hUpper _ _)

end PeriodicBands
