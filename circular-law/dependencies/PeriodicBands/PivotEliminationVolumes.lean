module

public import PeriodicBands.AdjointWeightedPivotChart
public import PeriodicBands.LowerBlockShearGraphVolume
public import PeriodicBands.MaximalChartShear
public import PeriodicBands.PivotSchurResidual

/-! # Both actual pivot elimination factors and their inverses have linear graph-volume cost -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def pivotRightCorrection {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (a : SquareMinorLabel N)
    (eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N) : Matrix (Fin a.1.val) (Fin s) ℂ :=
  (squareMinorMatrix Q a)⁻¹ * Q.submatrix a.2.1 (eCols ∘ Sum.inr)

def pivotLeftCorrection {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (a : SquareMinorLabel N)
    (eRows : (Fin a.1.val ⊕ Fin s) ≃ Fin N) : Matrix (Fin s) (Fin a.1.val) ℂ :=
  Q.submatrix (eRows ∘ Sum.inr) a.2.2 * (squareMinorMatrix Q a)⁻¹

theorem pivot_right_correction_eq_chart {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (a : SquareMinorLabel N) (eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N) :
    pivotRightCorrection Q a eCols =
      (maximalColumnChart (Q.submatrix a.2.1 id) a.2.2).submatrix id (eCols ∘ Sum.inr) := by
  rfl

theorem pivot_left_correction_adjoint_eq_chart {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (a : SquareMinorLabel N) (eRows : (Fin a.1.val ⊕ Fin s) ≃ Fin N) :
    (pivotLeftCorrection Q a eRows).conjTranspose =
      (maximalColumnChart (Q.conjTranspose.submatrix a.2.2 id) a.2.1).submatrix id (eRows ∘ Sum.inr) := by
  rw [pivotLeftCorrection, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv]
  unfold maximalColumnChart
  rw [Matrix.submatrix_mul _ _ id id (eRows ∘ Sum.inr) Function.bijective_id]
  rfl

theorem pivot_right_correction_volume_bound {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N) (hCols : ∀ j, eCols (Sum.inl j) = a.2.2 j) :
    rectangularGraphLogVolume (pivotRightCorrection Q a eCols) ≤ (N : ℝ) * Real.log 2 / 2 := by
  rw [pivot_right_correction_eq_chart]
  have h := weighted_pivot_maximal_row_chart Q hWeight a ha hMax
  exact maximal_chart_off_diagonal_volume_bound _ _ h.1 h.2 eCols hCols

theorem pivot_left_correction_volume_bound {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (eRows : (Fin a.1.val ⊕ Fin s) ≃ Fin N) (hRows : ∀ i, eRows (Sum.inl i) = a.2.1 i) :
    rectangularGraphLogVolume (pivotLeftCorrection Q a eRows) ≤ (N : ℝ) * Real.log 2 / 2 := by
  rw [← rectangular_graph_volume_adjoint (pivotLeftCorrection Q a eRows), pivot_left_correction_adjoint_eq_chart]
  have h := weighted_pivot_adjoint_maximal_row_chart Q hWeight a ha hMax
  exact maximal_chart_off_diagonal_volume_bound _ _ h.1 h.2 eRows hRows

theorem pivot_elimination_shear_volume_bounds {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N)
    (hRows : ∀ i, eRows (Sum.inl i) = a.2.1 i) (hCols : ∀ j, eCols (Sum.inl j) = a.2.2 j) :
    graphLogVolume (lowerBlockShear (pivotLeftCorrection Q a eRows)) ≤ 2 * N * Real.log 2 ∧
      graphLogVolume (lowerBlockShear (pivotLeftCorrection Q a eRows))⁻¹ ≤ 2 * N * Real.log 2 ∧
      graphLogVolume (upperBlockShear (pivotRightCorrection Q a eCols)) ≤ 2 * N * Real.log 2 ∧
      graphLogVolume (upperBlockShear (pivotRightCorrection Q a eCols))⁻¹ ≤ 2 * N * Real.log 2 := by
  have hX := pivot_right_correction_volume_bound Q hWeight a ha hMax eCols hCols
  have hY := pivot_left_correction_volume_bound Q hWeight a ha hMax eRows hRows
  have hL := lower_block_shear_graph_volume_bound (pivotLeftCorrection Q a eRows)
  have hLi := lower_block_shear_inverse_graph_volume_bound (pivotLeftCorrection Q a eRows)
  have hU := upper_block_shear_graph_volume_bound (pivotRightCorrection Q a eCols)
  have hUi := upper_block_shear_inverse_graph_volume_bound (pivotRightCorrection Q a eCols)
  have hDim : a.1.val + s = N := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr eRows
  rw [hDim] at hL hLi hU hUi
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

end PeriodicBands
