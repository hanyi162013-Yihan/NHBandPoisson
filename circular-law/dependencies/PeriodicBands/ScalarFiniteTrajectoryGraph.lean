module

public import PeriodicBands.ScalarRecurrenceGeneratedPanel
public import PeriodicBands.FiniteCoordinateMatrixSplit

/-! # The actual finite original recurrence kernel is the graph of its generated trajectory coordinates -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2400000

def scalarGeneratedTrajectoryPanel {w n : ℕ} (hw : 0 < w) (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    Matrix (Fin n) (Fin (2 * w)) ℂ :=
  (scalarFiniteTrajectoryFrame hw a z).submatrix (Fin.natAdd (2 * w)) id

theorem scalar_finite_trajectory_graph_equation {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (hβ : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0) :
    scalarRecurrenceInitialPanel a z + scalarRecurrenceGeneratedPanel a z * scalarGeneratedTrajectoryPanel hw a z = 0 := by
  have h := finite_coordinate_matrix_mul_split (scalarFiniteRecurrenceMatrix a z) (scalarFiniteTrajectoryFrame hw a z)
  rw [scalar_finite_trajectory_frame_annihilated hw a z hβ, scalar_finite_trajectory_frame_initial hw a z,
    Matrix.mul_one] at h
  exact h.symm

theorem scalar_boundary_trajectory_evaluation {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (C : Matrix (Fin (2 * w)) (Fin (2 * w + n)) ℂ) :
    C * scalarFiniteTrajectoryFrame hw a z = C.submatrix id (Fin.castAdd n) +
      C.submatrix id (Fin.natAdd (2 * w)) * scalarGeneratedTrajectoryPanel hw a z := by
  rw [finite_coordinate_matrix_mul_split, scalar_finite_trajectory_frame_initial hw a z, Matrix.mul_one]
  rfl

end PeriodicBands
