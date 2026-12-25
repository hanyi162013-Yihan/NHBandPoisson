module

public import PeriodicBands.BorderedMinorSingularBound
public import PeriodicBands.GraphVolumeSingularQuantile

/-! # The half-dimension cutoff controls bordered ratios by graph volume -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000

theorem half_pivot_border_ratio_graph_bound {N : ℕ} (hN : 0 < N)
    (Q : Matrix (Fin N) (Fin N) ℂ) {weight : ℝ} (hWeight : 0 < weight)
    (a : SquareMinorLabel N) (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (hOrder : a.1.val = N / 2) (rows cols : Fin (a.1.val + 1) ↪ Fin N) :
    ‖(Q.submatrix rows cols).det‖ / ‖(squareMinorMatrix Q a).det‖ ≤
      N * Real.exp (2 * graphLogVolume Q / N) := by
  have h := weighted_pivot_border_ratio_singular_bound Q hWeight a ha hMax rows cols
  have hS : matrixSingularValues Q a.1.val ≤ Real.exp (2 * graphLogVolume Q / N) := by
    rw [hOrder]
    exact matrix_half_singular_graph_bound hN Q
  have hDim : ((a.1.val + 1 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (show a.1.val + 1 ≤ N by rw [hOrder]; omega)
  exact h.trans (mul_le_mul hDim hS (Q.toEuclideanLin.singularValues_nonneg _) (Nat.cast_nonneg N))

def pivotBorderRatioMatrix {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (a : SquareMinorLabel N)
    (rows cols : Fin s → (Fin (a.1.val + 1) ↪ Fin N)) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j => (Q.submatrix (rows i) (cols j)).det / (squareMinorMatrix Q a).det

theorem half_pivot_border_ratio_operator_bound {N s : ℕ} (hN : 0 < N) (hs : s ≤ N)
    (Q : Matrix (Fin N) (Fin N) ℂ) {weight : ℝ} (hWeight : 0 < weight)
    (a : SquareMinorLabel N) (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (hOrder : a.1.val = N / 2) (rows cols : Fin s → (Fin (a.1.val + 1) ↪ Fin N)) :
    ‖pivotBorderRatioMatrix Q a rows cols‖ ≤ (N : ℝ) ^ 2 * Real.exp (2 * graphLogVolume Q / N) := by
  let B := (N : ℝ) * Real.exp (2 * graphLogVolume Q / N)
  have hEntry (i j : Fin s) : ‖pivotBorderRatioMatrix Q a rows cols i j‖ ≤ B := by
    simp only [pivotBorderRatioMatrix, norm_div]
    exact half_pivot_border_ratio_graph_bound hN Q hWeight a ha hMax hOrder (rows i) (cols j)
  have hOp := square_operator_le_dimension_mul_entry_bound (pivotBorderRatioMatrix Q a rows cols)
    (show 0 ≤ B by dsimp only [B]; positivity) hEntry
  have hDim : (s : ℝ) ≤ N := Nat.cast_le.mpr hs
  have hScaled := mul_le_mul_of_nonneg_right hDim (show 0 ≤ B by dsimp only [B]; positivity)
  exact hOp.trans (hScaled.trans_eq (by dsimp only [B]; ring))

end PeriodicBands
