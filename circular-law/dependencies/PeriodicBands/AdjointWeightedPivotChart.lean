module

public import PeriodicBands.WeightedPivotChartVolume
public import PeriodicBands.GraphVolumeCoordinateBasics

/-! # The second elimination chart comes from the same weighted pivot in the adjoint matrix -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

theorem adjoint_weighted_square_minor_score {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (weight : ℝ) (a : SquareMinorLabel N) :
    weightedSquareMinorScore Q.conjTranspose weight (transposeSquareMinorLabel a) =
      weightedSquareMinorScore Q weight a := by
  have hMat : squareMinorMatrix Q.conjTranspose (transposeSquareMinorLabel a) =
      (squareMinorMatrix Q a).conjTranspose := rfl
  unfold weightedSquareMinorScore
  rw [hMat, Matrix.det_conjTranspose, norm_star]
  rfl

theorem weighted_pivot_adjoint_maximal_row_chart {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    ((Q.conjTranspose.submatrix a.2.2 id).submatrix id a.2.1).det ≠ 0 ∧
      ∀ d : Fin a.1.val → Fin N,
        ‖((Q.conjTranspose.submatrix a.2.2 id).submatrix id d).det‖ ≤
          ‖((Q.conjTranspose.submatrix a.2.2 id).submatrix id a.2.1).det‖ := by
  apply weighted_pivot_maximal_row_chart Q.conjTranspose hWeight (transposeSquareMinorLabel a)
  · rwa [adjoint_weighted_square_minor_score]
  · intro b hb
    have h := hMax (transposeSquareMinorLabel b) hb
    have hEq := adjoint_weighted_square_minor_score Q weight (transposeSquareMinorLabel b)
    rw [transpose_square_minor_label_involutive] at hEq
    rw [hEq, adjoint_weighted_square_minor_score]
    exact h

theorem weighted_pivot_adjoint_row_chart_volume_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    rectangularLogVolume (maximalColumnChart (Q.conjTranspose.submatrix a.2.2 id) a.2.1) ≤
      (N : ℝ) * Real.log 2 / 2 := by
  have h := weighted_pivot_adjoint_maximal_row_chart Q hWeight a ha hMax
  exact maximal_column_chart_row_log_volume_bound _ _ h.1 h.2

end PeriodicBands
