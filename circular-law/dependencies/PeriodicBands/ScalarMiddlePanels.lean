module

public import PeriodicBands.RowwiseTestedSampling
public import PeriodicBands.OriginalMiddleIndependentHistory

/-! # The actual coefficient panels of W scalar recurrence rows -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

def scalarMiddleSquareColumns (w : ℕ) (i : Fin w) : Fin w ↪o Fin (2 * w + 1) :=
  OrderEmbedding.ofStrictMono (fun j => ⟨w + j.val - i.val, by omega⟩) (by
    intro j k h
    change j.val < k.val at h
    change w + j.val - i.val < w + k.val - i.val
    omega)

def scalarMiddleLeftPanel {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) : Matrix (Fin w) (Fin w) ℂ :=
  fun i j => if h : i.val ≤ j.val then a i ⟨j.val - i.val, by omega⟩ else 0

def scalarMiddleRightPanel {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) : Matrix (Fin w) (Fin w) ℂ :=
  fun i j => if h : j.val ≤ i.val then a i ⟨2 * w + j.val - i.val, by omega⟩ else 0

def scalarMiddleSquare {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) : Matrix (Fin w) (Fin w) ℂ :=
  fun i j => a i (scalarMiddleSquareColumns w i j)

theorem scalar_middle_left_upper_triangular {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) :
    (scalarMiddleLeftPanel a).IsUpperTriangular := by
  intro i j hij
  simp only [scalarMiddleLeftPanel, show ¬i.val ≤ j.val by exact Nat.not_le.mpr hij, dite_false]

theorem scalar_middle_right_lower_triangular {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) :
    (scalarMiddleRightPanel a).IsLowerTriangular := by
  intro i j hij
  simp only [scalarMiddleRightPanel, show ¬j.val ≤ i.val by exact Nat.not_le.mpr hij, dite_false]

theorem scalar_middle_left_diagonal {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) (i : Fin w) :
    scalarMiddleLeftPanel a i i = a i ⟨0, by omega⟩ := by simp [scalarMiddleLeftPanel]

theorem scalar_middle_right_diagonal {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) (i : Fin w) :
    scalarMiddleRightPanel a i i = a i ⟨2 * w, by omega⟩ := by
  simp only [scalarMiddleRightPanel, le_refl, dite_true]
  congr 2
  omega

theorem scalar_middle_left_det {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) :
    (scalarMiddleLeftPanel a).det = ∏ i, a i ⟨0, by omega⟩ := by
  rw [Matrix.det_of_isUpperTriangular (scalar_middle_left_upper_triangular a)]
  simp only [scalar_middle_left_diagonal]

theorem scalar_middle_right_det {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ) :
    (scalarMiddleRightPanel a).det = ∏ i, a i ⟨2 * w, by omega⟩ := by
  rw [Matrix.det_of_isLowerTriangular _ (scalar_middle_right_lower_triangular a)]
  simp only [scalar_middle_right_diagonal]

theorem scalar_middle_panels_isUnit {w : ℕ} (a : Fin w → Fin (2 * w + 1) → ℂ)
    (hLeft : ∀ i, a i ⟨0, by omega⟩ ≠ 0) (hRight : ∀ i, a i ⟨2 * w, by omega⟩ ≠ 0) :
    IsUnit (scalarMiddleLeftPanel a) ∧ IsUnit (scalarMiddleRightPanel a) := by
  constructor
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [isUnit_iff_ne_zero, scalar_middle_left_det]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hLeft i)
  · apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [isUnit_iff_ne_zero, scalar_middle_right_det]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hRight i)

theorem scalar_middle_left_label_not_tested {w : ℕ} (i j : Fin w) (hij : i.val ≤ j.val) :
    (⟨j.val - i.val, by omega⟩ : Fin (2 * w + 1)) ∉ testedColumnSupport (scalarMiddleSquareColumns w i) := by
  intro h
  rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
  have hv := congrArg Fin.val hk
  change w + k.val - i.val = j.val - i.val at hv
  omega

theorem scalar_middle_right_label_not_tested {w : ℕ} (i j : Fin w) (hij : j.val ≤ i.val) :
    (⟨2 * w + j.val - i.val, by omega⟩ : Fin (2 * w + 1)) ∉ testedColumnSupport (scalarMiddleSquareColumns w i) := by
  intro h
  rcases Finset.mem_image.mp h with ⟨k, _, hk⟩
  have hv := congrArg Fin.val hk
  change w + k.val - i.val = 2 * w + j.val - i.val at hv
  omega

theorem scalar_middle_panels_ignore_tested_labels {w : ℕ}
    (a b : Fin w → Fin (2 * w + 1) → ℂ)
    (hOutside : ∀ i k, k ∉ testedColumnSupport (scalarMiddleSquareColumns w i) → a i k = b i k) :
    scalarMiddleLeftPanel a = scalarMiddleLeftPanel b ∧ scalarMiddleRightPanel a = scalarMiddleRightPanel b := by
  constructor
  · ext i j
    by_cases hij : i.val ≤ j.val
    · simp only [scalarMiddleLeftPanel, hij, dite_true]
      exact hOutside i _ (scalar_middle_left_label_not_tested i j hij)
    · simp only [scalarMiddleLeftPanel, hij, dite_false]
  · ext i j
    by_cases hij : j.val ≤ i.val
    · simp only [scalarMiddleRightPanel, hij, dite_true]
      exact hOutside i _ (scalar_middle_right_label_not_tested i j hij)
    · simp only [scalarMiddleRightPanel, hij, dite_false]

end PeriodicBands
