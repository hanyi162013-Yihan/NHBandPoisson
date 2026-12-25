module

public import PeriodicBands.PivotEliminationVolumes

/-! # Exact pivot factorization and the graph-volume balance with its actual Schur residual -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

theorem pivot_ordered_block_matrix {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (a : SquareMinorLabel N) (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N)
    (hRows : ∀ i, eRows (Sum.inl i) = a.2.1 i) (hCols : ∀ j, eCols (Sum.inl j) = a.2.2 j) :
    Q.submatrix eRows eCols = Matrix.fromBlocks (squareMinorMatrix Q a)
      (Q.submatrix a.2.1 (eCols ∘ Sum.inr)) (Q.submatrix (eRows ∘ Sum.inr) a.2.2)
      (Q.submatrix (eRows ∘ Sum.inr) (eCols ∘ Sum.inr)) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [squareMinorMatrix, hRows, hCols]

theorem pivot_ordered_factorization {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (a : SquareMinorLabel N) (hDet : (squareMinorMatrix Q a).det ≠ 0)
    (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N)
    (hRows : ∀ i, eRows (Sum.inl i) = a.2.1 i) (hCols : ∀ j, eCols (Sum.inl j) = a.2.2 j) :
    Q.submatrix eRows eCols = lowerBlockShear (pivotLeftCorrection Q a eRows) *
      Matrix.fromBlocks (squareMinorMatrix Q a) 0 0 (pivotSchurResidual Q a eRows eCols) *
      upperBlockShear (pivotRightCorrection Q a eCols) := by
  let K := squareMinorMatrix Q a
  letI : Invertible K := ((Matrix.isUnit_iff_isUnit_det K).mpr (isUnit_iff_ne_zero.mpr hDet)).invertible
  rw [pivot_ordered_block_matrix Q a eRows eCols hRows hCols]
  have h := Matrix.fromBlocks_eq_of_invertible₁₁ K
    (Q.submatrix a.2.1 (eCols ∘ Sum.inr)) (Q.submatrix (eRows ∘ Sum.inr) a.2.2)
    (Q.submatrix (eRows ∘ Sum.inr) (eCols ∘ Sum.inr))
  rw [Matrix.invOf_eq_nonsing_inv] at h
  exact h

theorem weighted_pivot_graph_volume_balance {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    {weight : ℝ} (hWeight : 0 < weight) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N)
    (hRows : ∀ i, eRows (Sum.inl i) = a.2.1 i) (hCols : ∀ j, eCols (Sum.inl j) = a.2.2 j) :
    |graphLogVolume Q - graphLogVolume (squareMinorMatrix Q a) -
      graphLogVolume (pivotSchurResidual Q a eRows eCols)| ≤ 4 * N * Real.log 2 := by
  let L := lowerBlockShear (pivotLeftCorrection Q a eRows)
  let U := upperBlockShear (pivotRightCorrection Q a eCols)
  let H := Matrix.fromBlocks (squareMinorMatrix Q a) 0 0 (pivotSchurResidual Q a eRows eCols)
  let T := Q.submatrix eRows eCols
  letI : LinearOrder (Fin a.1.val ⊕ Fin s) := LinearOrder.lift' eRows eRows.injective
  have hDet := norm_pos_iff.mp (weighted_minor_det_positive Q hWeight a ha)
  have hFactor : T = L * H * U := pivot_ordered_factorization Q a hDet eRows eCols hRows hCols
  have hT : graphLogVolume T = graphLogVolume Q := graph_log_volume_reindex_equivs Q eRows eCols
  have hH : graphLogVolume H = graphLogVolume (squareMinorMatrix Q a) +
      graphLogVolume (pivotSchurResidual Q a eRows eCols) := graph_log_volume_block_diagonal _ _
  have hCosts := pivot_elimination_shear_volume_bounds Q hWeight a ha hMax eRows eCols hRows hCols
  have hForward₁ := graphLogVolume_mul_le L H
  have hForward₂ := graphLogVolume_mul_le (L * H) U
  rw [← hFactor, hT] at hForward₂
  rw [hH] at hForward₁
  have hLiL : L⁻¹ * L = 1 := by
    dsimp only [L]
    rw [lower_block_shear_inverse]
    simp only [lowerBlockShear, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_add_cancel, Matrix.fromBlocks_one]
  have hUUi : U * U⁻¹ = 1 := by
    dsimp only [U]
    rw [upper_block_shear_inverse]
    simp only [upperBlockShear, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_add_cancel, Matrix.fromBlocks_one]
  have hBack : L⁻¹ * T * U⁻¹ = H := by
    rw [hFactor]
    calc
      _ = (L⁻¹ * L) * H * (U * U⁻¹) := by simp only [Matrix.mul_assoc]
      _ = H := by rw [hLiL, hUUi, Matrix.one_mul, Matrix.mul_one]
  have hReverse₁ := graphLogVolume_mul_le L⁻¹ T
  have hReverse₂ := graphLogVolume_mul_le (L⁻¹ * T) U⁻¹
  rw [hBack, hH] at hReverse₂
  rw [hT] at hReverse₁
  apply abs_le.mpr
  exact ⟨by nlinarith [hCosts.2.1, hCosts.2.2.2], by nlinarith [hCosts.1, hCosts.2.2.1]⟩

end PeriodicBands
