module

public import PeriodicBands.CappedWeightedPivotBounds
public import PeriodicBands.MaximalColumnChartVolume

/-! # The common weighted pivot has bounded entries and a linear row-chart volume cost -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem weighted_pivot_maximal_row_chart {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    ((Q.submatrix a.2.1 id).submatrix id a.2.2).det ≠ 0 ∧
      ∀ d : Fin a.1.val → Fin N,
        ‖((Q.submatrix a.2.1 id).submatrix id d).det‖ ≤
          ‖((Q.submatrix a.2.1 id).submatrix id a.2.2).det‖ := by
  have hDet := norm_pos_iff.mp (weighted_minor_det_positive Q hWeight a ha)
  refine ⟨by simpa only [squareMinorMatrix, Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp] using hDet, ?_⟩
  intro d
  let b : SquareMinorLabel N := ⟨a.1, (a.2.1, d)⟩
  have h := weighted_minor_same_order_bound Q hWeight a b rfl (hMax b rfl)
  simpa only [squareMinorMatrix, Matrix.submatrix_submatrix, Function.comp_id, Function.id_comp] using h

theorem weighted_pivot_row_chart_entry_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (i : Fin a.1.val) (j : Fin N) :
    ‖maximalColumnChart (Q.submatrix a.2.1 id) a.2.2 i j‖ ≤ 1 := by
  have h := weighted_pivot_maximal_row_chart Q hWeight a ha hMax
  exact maximal_column_chart_entry_bound _ _ h.1 h.2 i j

theorem weighted_pivot_row_chart_volume_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    rectangularLogVolume (maximalColumnChart (Q.submatrix a.2.1 id) a.2.2) ≤
      (N : ℝ) * Real.log 2 / 2 := by
  have h := weighted_pivot_maximal_row_chart Q hWeight a ha hMax
  exact maximal_column_chart_row_log_volume_bound _ _ h.1 h.2

def transposeSquareMinorLabel {N : ℕ} (a : SquareMinorLabel N) : SquareMinorLabel N :=
  ⟨a.1, (a.2.2, a.2.1)⟩

theorem transpose_square_minor_label_involutive {N : ℕ} (a : SquareMinorLabel N) :
    transposeSquareMinorLabel (transposeSquareMinorLabel a) = a := by cases a; rfl

theorem transpose_weighted_square_minor_score {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (weight : ℝ) (a : SquareMinorLabel N) :
    weightedSquareMinorScore Q.transpose weight (transposeSquareMinorLabel a) =
      weightedSquareMinorScore Q weight a := by
  have hMat : squareMinorMatrix Q.transpose (transposeSquareMinorLabel a) =
      (squareMinorMatrix Q a).transpose := rfl
  unfold weightedSquareMinorScore
  rw [hMat, Matrix.det_transpose]
  rfl

theorem weighted_pivot_transposed_row_chart_volume_bound {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a) :
    rectangularLogVolume (maximalColumnChart (Q.transpose.submatrix a.2.2 id) a.2.1) ≤
      (N : ℝ) * Real.log 2 / 2 := by
  apply weighted_pivot_row_chart_volume_bound Q.transpose hWeight (transposeSquareMinorLabel a)
  · rwa [transpose_weighted_square_minor_score]
  · intro b hb
    have h := hMax (transposeSquareMinorLabel b) hb
    have hEq := transpose_weighted_square_minor_score Q weight (transposeSquareMinorLabel b)
    rw [transpose_square_minor_label_involutive] at hEq
    rw [hEq, transpose_weighted_square_minor_score]
    exact h

end PeriodicBands
