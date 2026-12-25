module

public import PeriodicBands.ScalarFiniteRecurrenceMatrix

/-! # The actual finite trajectory frame has identity initial coordinates, the actual word at its terminal coordinates, and lies in the recurrence kernel -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2500000

def scalarFiniteTrajectoryFrame {w n : ℕ} (hw : 0 < w) (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    Matrix (Fin (2 * w + n)) (Fin (2 * w)) ℂ :=
  fun p i => scalarWordTrajectory hw (scalarFiniteRowAt a) z (Pi.single i 1) p.val

def scalarTerminalCoordinate {w n : ℕ} (i : Fin (2 * w)) : Fin (2 * w + n) := ⟨n + i.val, by omega⟩

theorem scalar_finite_trajectory_frame_initial {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    (scalarFiniteTrajectoryFrame hw a z).submatrix (Fin.castAdd n) id = 1 := by
  ext i j
  simp only [Matrix.submatrix_apply, scalarFiniteTrajectoryFrame, Fin.val_castAdd,
    scalar_word_trajectory_initial, id_eq, Pi.single_apply, Matrix.one_apply]

theorem scalar_finite_trajectory_frame_terminal {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) :
    (scalarFiniteTrajectoryFrame hw a z).submatrix (scalarTerminalCoordinate (w := w) (n := n)) id =
      scalarWordPrefix (scalarFiniteRowAt a) z n := by
  ext i j
  change scalarWordTrajectory hw (scalarFiniteRowAt a) z (Pi.single j 1) (n + i.val) = _
  rw [← scalar_word_state_trajectory hw, scalarWordState, Matrix.mulVec_single_one]
  rfl

theorem scalar_finite_trajectory_frame_annihilated {w n : ℕ} (hw : 0 < w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ) (hβ : ∀ t, a t ⟨2 * w, by omega⟩ ≠ 0) :
    scalarFiniteRecurrenceMatrix a z * scalarFiniteTrajectoryFrame hw a z = 0 := by
  ext t i
  have h := congrFun (scalar_finite_trajectory_annihilated hw a z (Pi.single i 1) hβ) t
  exact h

end PeriodicBands
