module

public import PeriodicBands.ScalarFiniteTrajectoryFrame

/-! # Initial and terminal coordinate restrictions read the identity and the actual transfer word from the trajectory frame -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

def scalarInitialRestriction (w n : ℕ) : Matrix (Fin (2 * w)) (Fin (2 * w + n)) ℂ :=
  (1 : Matrix (Fin (2 * w + n)) (Fin (2 * w + n)) ℂ).submatrix (Fin.castAdd n) id

def scalarTerminalRestriction (w n : ℕ) : Matrix (Fin (2 * w)) (Fin (2 * w + n)) ℂ :=
  (1 : Matrix (Fin (2 * w + n)) (Fin (2 * w + n)) ℂ).submatrix (scalarTerminalCoordinate (w := w) (n := n)) id

theorem matrix_coordinate_restriction_mul {d n r : ℕ} (f : Fin d → Fin n)
    (A : Matrix (Fin n) (Fin r) ℂ) :
    (1 : Matrix (Fin n) (Fin n) ℂ).submatrix f id * A = A.submatrix f id := by
  ext i j
  simp [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]

theorem scalar_initial_restriction_trajectory {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    scalarInitialRestriction w n * scalarFiniteTrajectoryFrame hw a z = 1 := by
  rw [scalarInitialRestriction, matrix_coordinate_restriction_mul, scalar_finite_trajectory_frame_initial]

theorem scalar_terminal_restriction_trajectory {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    scalarTerminalRestriction w n * scalarFiniteTrajectoryFrame hw a z = scalarWordPrefix (scalarFiniteRowAt a) z n := by
  rw [scalarTerminalRestriction, matrix_coordinate_restriction_mul, scalar_finite_trajectory_frame_terminal]

end PeriodicBands
