module

public import PeriodicBands.ScalarFiniteTrajectoryGraph
public import PeriodicBands.KernelGraphCompletionDeterminant

/-! # The actual recurrence completion determinant equals the endpoint clearing times its trajectory-boundary determinant -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2600000

def scalarBoundaryCompletionMatrix {w n : ℕ} (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (C : Matrix (Fin (2 * w)) (Fin (2 * w + n)) ℂ) :
    Matrix (Fin (2 * w) ⊕ Fin n) (Fin (2 * w) ⊕ Fin n) ℂ :=
  Matrix.fromBlocks (C.submatrix id (Fin.castAdd n)) (C.submatrix id (Fin.natAdd (2 * w)))
    (scalarRecurrenceInitialPanel a z) (scalarRecurrenceGeneratedPanel a z)

theorem scalar_boundary_completion_determinant {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (hβ : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0)
    (C : Matrix (Fin (2 * w)) (Fin (2 * w + n)) ℂ) :
    (scalarBoundaryCompletionMatrix a z C).det = (∏ t, a t ⟨2 * w, by omega⟩) *
      (C * scalarFiniteTrajectoryFrame hw a z).det := by
  rw [scalarBoundaryCompletionMatrix, kernel_graph_completion_determinant
    (scalarRecurrenceInitialPanel a z) (scalarRecurrenceGeneratedPanel a z)
    (C.submatrix id (Fin.castAdd n)) (C.submatrix id (Fin.natAdd (2 * w)))
    (scalarGeneratedTrajectoryPanel hw a z) (scalar_finite_trajectory_graph_equation hw a z hβ),
    scalar_recurrence_generated_panel_det hw a z, ← scalar_boundary_trajectory_evaluation hw a z C]

theorem scalar_boundary_completion_determinant_norm_sq {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (hβ : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0)
    (C : Matrix (Fin (2 * w)) (Fin (2 * w + n)) ℂ) :
    ‖(scalarBoundaryCompletionMatrix a z C).det‖ ^ 2 =
      (∏ t, ‖a t ⟨2 * w, by omega⟩‖ ^ 2) * ‖(C * scalarFiniteTrajectoryFrame hw a z).det‖ ^ 2 := by
  rw [scalar_boundary_completion_determinant hw a z hβ C, norm_mul, mul_pow]
  congr 1
  rw [norm_prod, Finset.prod_pow]

end PeriodicBands
