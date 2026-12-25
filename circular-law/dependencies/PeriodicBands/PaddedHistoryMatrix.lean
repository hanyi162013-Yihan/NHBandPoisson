module

public import PeriodicBands.ChronologicalProjectionHistory
public import PeriodicBands.LargeCoordinateNormal
public import PeriodicBands.DeformedKernelCoordinates

/-! # Actual past rows embedded in a square matrix

Padding with zero rows lets the square sparse-kernel estimate apply to the
same chronological projection, including dependent histories.
-/

@[expose] public section
noncomputable section
open Matrix ContinuousLinearMap
open scoped BigOperators Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def paddedHistoryMatrix {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω) :
    Matrix (Fin w) (Fin w) ℂ :=
  fun i j => if hi : i.val < n then row i.val (x ⟨i.val, hi⟩) j else 0

theorem chronologicalProjection_fixes_padded_history {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (n : ℕ) (x : Fin n → Ω) (i : Fin w) :
    chronologicalProjection row n x (WithLp.toLp 2 (paddedHistoryMatrix row n x i)) =
      WithLp.toLp 2 (paddedHistoryMatrix row n x i) := by
  classical
  by_cases hi : i.val < n
  · have hRow : WithLp.toLp 2 (paddedHistoryMatrix row n x i) = row i.val (x ⟨i.val, hi⟩) := by
      ext j
      simp [paddedHistoryMatrix, hi]
    rw [hRow]
    exact chronologicalProjection_fixes_past_row row n x ⟨i.val, hi⟩
  · have hRow : WithLp.toLp 2 (paddedHistoryMatrix row n x i) = 0 := by
      ext j
      simp [paddedHistoryMatrix, hi]
    rw [hRow, map_zero]

theorem padded_history_kernel_bound_gives_normal {Ω : Type*} {w n k : ℕ} {β : ℝ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (x : Fin n → Ω) (hn : n < w)
    (hKernel : ∀ u : EuclideanSpace ℂ (Fin w), ‖u‖ = 1 →
      paddedHistoryMatrix row n x *ᵥ (u : Fin w → ℂ) = 0 →
      k ≤ ((Finset.univ : Finset (Fin w)).filter (fun i => β ≤ ‖u i‖)).card) :
    LargeCoordinateNormal (1 - chronologicalProjection row n x) β k := by
  apply row_kernel_bounds_give_large_coordinate_normal (paddedHistoryMatrix row n x)
    (chronologicalProjection row n x) (chronologicalProjection_is_projection row n x)
    (chronologicalProjection_fixes_padded_history row n x) _ hKernel
  exact lt_of_lt_of_le (Nat.sub_pos_of_lt hn) (chronologicalProjection_complement_finrank_ge row n x)

end PeriodicBands
