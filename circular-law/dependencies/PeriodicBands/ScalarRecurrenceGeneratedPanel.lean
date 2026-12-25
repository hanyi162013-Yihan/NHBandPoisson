module

public import PeriodicBands.ScalarFiniteRecurrenceMatrix
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! # The actual generated-coordinate recurrence panel is triangular with exactly the endpoint pivots -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

def scalarRecurrenceInitialPanel {w n : ℕ} (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin (2 * w)) ℂ :=
  (scalarFiniteRecurrenceMatrix a z).submatrix id (Fin.castAdd n)

def scalarRecurrenceGeneratedPanel {w n : ℕ} (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (scalarFiniteRecurrenceMatrix a z).submatrix id (Fin.natAdd (2 * w))

theorem scalar_recurrence_generated_panel_lower_triangular {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) : (scalarRecurrenceGeneratedPanel a z).IsLowerTriangular := by
  intro i j hij
  have hji : i.val < j.val := hij
  have hOut : ¬(i.val ≤ 2 * w + j.val ∧ 2 * w + j.val ≤ i.val + 2 * w) := by omega
  have hCenter : 2 * w + j.val ≠ i.val + w := by omega
  simp only [scalarRecurrenceGeneratedPanel, Matrix.submatrix_apply, id_eq, scalarFiniteRecurrenceMatrix,
    Fin.val_natAdd, scalarFiniteWindowCoefficient, hOut, dite_false, hCenter, ite_false, sub_zero]

theorem scalar_recurrence_generated_panel_diagonal {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (t : Fin n) :
    scalarRecurrenceGeneratedPanel a z t t = a t ⟨2 * w, by omega⟩ := by
  have hIn : t.val ≤ 2 * w + t.val ∧ 2 * w + t.val ≤ t.val + 2 * w := by omega
  have hCenter : 2 * w + t.val ≠ t.val + w := by omega
  simp only [scalarRecurrenceGeneratedPanel, Matrix.submatrix_apply, id_eq, scalarFiniteRecurrenceMatrix,
    Fin.val_natAdd, scalarFiniteWindowCoefficient, hIn, and_self, dite_true, hCenter, ite_false, sub_zero]
  congr 1
  apply Fin.ext
  change 2 * w + t.val - t.val = 2 * w
  omega

theorem scalar_recurrence_generated_panel_det {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    (scalarRecurrenceGeneratedPanel a z).det = ∏ t, a t ⟨2 * w, by omega⟩ := by
  rw [Matrix.det_of_isLowerTriangular _ (scalar_recurrence_generated_panel_lower_triangular hw a z)]
  exact Finset.prod_congr rfl (fun t _ => scalar_recurrence_generated_panel_diagonal hw a z t)

theorem scalar_recurrence_generated_panel_isUnit {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (hβ : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0) :
    IsUnit (scalarRecurrenceGeneratedPanel a z) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [scalar_recurrence_generated_panel_det hw a z]
  exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun t _ => hβ t))

end PeriodicBands
