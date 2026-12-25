module

public import PeriodicBands.RectangularVolumeCompensation
public import PeriodicBands.DeformedGraphBudget

/-! # Zero-padding rectangular rows preserves their actual graph volume -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def padRectangularRows {m w : ℕ} (A : Matrix (Fin m) (Fin w) ℂ) : Matrix (Fin w) (Fin w) ℂ :=
  fun i j => if hi : i.val < m then A ⟨i.val, hi⟩ j else 0

theorem padRectangularRows_castLE {m w : ℕ} (h : m ≤ w) (A : Matrix (Fin m) (Fin w) ℂ) (i : Fin m) (j : Fin w) :
    padRectangularRows A (i.castLE h) j = A i j := by simp [padRectangularRows, i.isLt]

theorem padRectangularRows_outside_range {m w : ℕ} (h : m ≤ w)
    (A : Matrix (Fin m) (Fin w) ℂ) (i : Fin w) (hi : i ∉ Set.range (Fin.castLE h)) (j : Fin w) :
    padRectangularRows A i j = 0 := by
  have hNot : ¬i.val < m := by
    intro hm
    exact hi ⟨⟨i.val, hm⟩, Fin.ext rfl⟩
  simp [padRectangularRows, hNot]

theorem padRectangularRows_column_gram {m w : ℕ} (h : m ≤ w) (A : Matrix (Fin m) (Fin w) ℂ) :
    (padRectangularRows A).conjTranspose * padRectangularRows A = A.conjTranspose * A := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro k hk
    rw [padRectangularRows_outside_range h A k hk i, star_zero, zero_mul]
  · intro k
    rw [padRectangularRows_castLE, padRectangularRows_castLE]

theorem padRectangularRows_energy {m w : ℕ} (h : m ≤ w) (A : Matrix (Fin m) (Fin w) ℂ) :
    (∑ i, ∑ j, ‖padRectangularRows A i j‖ ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro i hi
    simp only [padRectangularRows_outside_range h A i hi, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), Finset.sum_const_zero]
  · intro i
    simp only [padRectangularRows_castLE]

theorem padRectangularRows_graphLogVolume {m w : ℕ} (h : m ≤ w) (A : Matrix (Fin m) (Fin w) ℂ) :
    graphLogVolume (padRectangularRows A) = rectangularGraphLogVolume A := by
  rw [graphLogVolume_eq_half_log_gramEnergy, rectangularGraphLogVolume_column_gram]
  unfold BernoulliLinearAlgebra.gramEnergy
  rw [padRectangularRows_column_gram h]

theorem padRectangularRows_add {m w : ℕ} (A B : Matrix (Fin m) (Fin w) ℂ) :
    padRectangularRows (A + B) = padRectangularRows A + padRectangularRows B := by
  ext i j
  by_cases hi : i.val < m <;> simp [padRectangularRows, hi]

theorem rectangular_graph_volume_noise_lower {m w : ℕ} (h : m ≤ w)
    (Z D : Matrix (Fin m) (Fin w) ℂ) {E : ℝ} (hEnergy : (∑ i, ∑ j, ‖Z i j‖ ^ 2) ≤ E) :
    rectangularGraphLogVolume D - E / 2 - (w : ℝ) * Real.log 2 ≤ rectangularGraphLogVolume (Z + D) := by
  have hNegEnergy : (∑ i, ∑ j, ‖(-padRectangularRows Z) i j‖ ^ 2) ≤ E := by
    simpa only [Matrix.neg_apply, norm_neg, padRectangularRows_energy h] using hEnergy
  have hBudget := deformed_graphLogVolume_le (-padRectangularRows Z) (padRectangularRows (Z + D)) hNegEnergy
  have hEq : -padRectangularRows Z + padRectangularRows (Z + D) = padRectangularRows D := by
    rw [padRectangularRows_add]
    abel
  rw [hEq, padRectangularRows_graphLogVolume h, padRectangularRows_graphLogVolume h] at hBudget
  linarith

end PeriodicBands
