module

public import PeriodicBands.CoordinateCompletionMinor
public import PeriodicBands.RecurrenceColumnPartition

/-! # The actual split coordinate boundary is exactly the list of selected deleted columns, and the actual completion is a stacked recurrence matrix -/

@[expose] public section
noncomputable section
open Matrix Set.powersetCard
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem scalar_coordinate_split_boundary_columns {w n m r : ℕ}
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) :
    (scalarSplitBoundary (n := n) (coordinateExteriorFrame I).transpose
      (coordinateExteriorFrame J).transpose).submatrix e id =
    (1 : Matrix (Fin (2 * w + n)) (Fin (2 * w + n)) ℂ).submatrix
      (fun i => finCongr (Nat.add_comm n (2 * w)) (recurrenceBoundaryColumnMap e I J i)) id := by
  unfold scalarSplitBoundary
  rw [coordinate_exterior_frame_transpose_mul, coordinate_exterior_frame_transpose_mul]
  ext i p
  cases h : e i with
  | inl k =>
    simp [Matrix.submatrix_apply, h, scalarInitialRestriction, recurrenceBoundaryColumnMap,
      recurrenceInitialColumnEmbedding, Matrix.one_apply, Fin.ext_iff]
  | inr k =>
    simp [Matrix.submatrix_apply, h, scalarTerminalRestriction, recurrenceBoundaryColumnMap,
      recurrenceTerminalColumnEmbedding, scalarTerminalCoordinate, Matrix.one_apply, Fin.ext_iff]

theorem scalar_boundary_completion_stacked {w n : ℕ}
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (C : Matrix (Fin (2 * w)) (Fin (2 * w + n)) ℂ) :
    scalarBoundaryCompletionMatrix a z C =
      (Matrix.fromRows C (scalarFiniteRecurrenceMatrix a z)).submatrix id finSumFinEquiv := by
  ext i j
  cases i <;> cases j <;> rfl

end PeriodicBands
