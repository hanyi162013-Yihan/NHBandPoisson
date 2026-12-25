module

public import PeriodicBands.ScalarCoordinateBoundaryColumns

/-! # Each literal cleared-word coordinate coefficient is the retained recurrence determinant in absolute value -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra Set.powersetCard
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

theorem scalar_word_minor_retained_determinant_norm {w n m r : ℕ}
    (hLength : 2 * w ≤ n) (hSize : m + r = 2 * w)
    (a : Fin n → Fin (2 * w + 1) → ℂ) (z : ℂ)
    (e : Fin (2 * w) ≃ (Fin m ⊕ Fin r))
    (I : Set.powersetCard (Fin (2 * w)) m) (J : Set.powersetCard (Fin (2 * w)) r) :
    ‖scalarWordMinorPolynomial a z e I J‖ =
      ‖((scalarFiniteRecurrenceMatrix a z).submatrix id
        (fun j => finCongr (Nat.add_comm n (2 * w))
          (ofFinEmbEquiv.symm (recurrenceRetainedColumns hLength hSize I J) j))).det‖ := by
  let eCol := (recurrenceColumnPartition hLength hSize e I J).trans (finCongr (Nat.add_comm n (2 * w)))
  have hBoundary : (scalarSplitBoundary (n := n) (coordinateExteriorFrame I).transpose
      (coordinateExteriorFrame J).transpose).submatrix e id =
      (1 : Matrix (Fin (2 * w + n)) (Fin (2 * w + n)) ℂ).submatrix (fun i => eCol (Sum.inl i)) id := by
    exact scalar_coordinate_split_boundary_columns e I J
  rw [scalarWordMinorPolynomial, scalar_boundary_completion_stacked, hBoundary]
  exact coordinate_completion_column_minor_norm finSumFinEquiv eCol (scalarFiniteRecurrenceMatrix a z)

end PeriodicBands
