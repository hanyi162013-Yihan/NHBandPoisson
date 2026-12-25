module

public import PeriodicBands.TrajectoryBoundaryRestrictions
public import PeriodicBands.ScalarBoundaryCompletion

/-! # A left initial boundary and a right terminal boundary evaluate exactly to X and Y times the chronological word -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2600000

def scalarSplitBoundary {w n p q : ℕ}
    (X : Matrix (Fin p) (Fin (2 * w)) ℂ) (Y : Matrix (Fin q) (Fin (2 * w)) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin (2 * w + n)) ℂ :=
  Matrix.fromRows (X * scalarInitialRestriction w n) (Y * scalarTerminalRestriction w n)

theorem scalar_split_boundary_trajectory {w n p q : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (X : Matrix (Fin p) (Fin (2 * w)) ℂ) (Y : Matrix (Fin q) (Fin (2 * w)) ℂ) :
    scalarSplitBoundary (n := n) X Y * scalarFiniteTrajectoryFrame hw a z =
      Matrix.fromRows X (Y * scalarWordPrefix (scalarFiniteRowAt a) z n) := by
  rw [scalarSplitBoundary, Matrix.fromRows_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    scalar_initial_restriction_trajectory hw a z, scalar_terminal_restriction_trajectory hw a z, Matrix.mul_one]

theorem matrix_row_submatrix_mul {ι κ ν η : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (B : Matrix κ ν ℂ) (f : η → ι) :
    A.submatrix f id * B = (A * B).submatrix f id := by
  ext i j
  rfl

theorem scalar_split_boundary_completion_determinant {w n p q : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (hβ : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0)
    (X : Matrix (Fin p) (Fin (2 * w)) ℂ) (Y : Matrix (Fin q) (Fin (2 * w)) ℂ)
    (e : Fin (2 * w) ≃ (Fin p ⊕ Fin q)) :
    (scalarBoundaryCompletionMatrix a z ((scalarSplitBoundary (n := n) X Y).submatrix e id)).det =
      (∏ t, a t ⟨2 * w, by omega⟩) *
        ((Matrix.fromRows X (Y * scalarWordPrefix (scalarFiniteRowAt a) z n)).submatrix e id).det := by
  rw [scalar_boundary_completion_determinant hw a z hβ, matrix_row_submatrix_mul,
    scalar_split_boundary_trajectory hw a z]

end PeriodicBands
