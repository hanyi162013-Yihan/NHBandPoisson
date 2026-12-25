module

public import PeriodicBands.GraphVolumeEnergy

/-! # Zeroing unrevealed rows and the deformation graph budget -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def pastRowMask {w : ℕ} (n : ℕ) (A : Matrix (Fin w) (Fin w) ℂ) : Matrix (Fin w) (Fin w) ℂ :=
  fun i j => if i.val < n then A i j else 0

def pastRowSelector (w n : ℕ) : Matrix (Fin w) (Fin w) ℂ :=
  Matrix.diagonal (fun i => if i.val < n then 1 else 0)

theorem pastRowMask_eq_selector_mul {w : ℕ} (n : ℕ) (A : Matrix (Fin w) (Fin w) ℂ) :
    pastRowMask n A = pastRowSelector w n * A := by
  ext i j
  rw [pastRowSelector, Matrix.diagonal_mul]
  by_cases h : i.val < n <;> simp [pastRowMask, h]

theorem pastRowMask_add {w : ℕ} (n : ℕ) (A B : Matrix (Fin w) (Fin w) ℂ) :
    pastRowMask n (A + B) = pastRowMask n A + pastRowMask n B := by
  ext i j
  by_cases h : i.val < n <;> simp [pastRowMask, h]

theorem pastRowMask_energy_le {w : ℕ} (n : ℕ) (A : Matrix (Fin w) (Fin w) ℂ) :
    (∑ i, ∑ j, ‖pastRowMask n A i j‖ ^ 2) ≤ ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases h : i.val < n
  · simp [pastRowMask, h]
  · simpa [pastRowMask, h] using sq_nonneg ‖A i j‖

theorem pastRowSelector_energy_le (w n : ℕ) :
    (∑ i, ∑ j, ‖pastRowSelector w n i j‖ ^ 2) ≤ (w : ℝ) := by
  classical
  calc
    _ = ∑ i : Fin w, ‖(if i.val < n then 1 else 0 : ℂ)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single i]
      · simp [pastRowSelector, Matrix.diagonal_apply]
      · intro j _ hji
        simp [pastRowSelector, Matrix.diagonal_apply, Ne.symm hji]
      · simp
    _ ≤ ∑ _i : Fin w, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs <;> norm_num
    _ = _ := by simp

theorem pastRowMask_graphLogVolume_le {w : ℕ} (n : ℕ) (A : Matrix (Fin w) (Fin w) ℂ) :
    graphLogVolume (pastRowMask n A) ≤ graphLogVolume A + (w : ℝ) / 2 := by
  rw [pastRowMask_eq_selector_mul]
  have h := graphLogVolume_mul_le (pastRowSelector w n) A
  have hEnergy := (graphLogVolume_le_half_energy (pastRowSelector w n)).trans
    (div_le_div_of_nonneg_right (pastRowSelector_energy_le w n) (by norm_num : (0 : ℝ) ≤ 2))
  linarith

end PeriodicBands
