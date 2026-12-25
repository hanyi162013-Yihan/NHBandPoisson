module

public import PeriodicBands.SchurBorderedEntry
public import PeriodicBands.FinitePivotOrder
public import PeriodicBands.HalfPivotBorderRatio

/-! # The actual Schur residual in pivot coordinates is the matrix of bordered ratios -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def pivotSchurResidual {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ) (a : SquareMinorLabel N)
    (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N) : Matrix (Fin s) (Fin s) ℂ :=
  Q.submatrix (eRows ∘ Sum.inr) (eCols ∘ Sum.inr) -
    Q.submatrix (eRows ∘ Sum.inr) a.2.2 * (squareMinorMatrix Q a)⁻¹ *
      Q.submatrix a.2.1 (eCols ∘ Sum.inr)

theorem pivot_border_det_eq_schur_entry {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (a : SquareMinorLabel N) (hDet : (squareMinorMatrix Q a).det ≠ 0)
    (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N)
    (hRows : ∀ i, eRows (Sum.inl i) = a.2.1 i) (hCols : ∀ j, eCols (Sum.inl j) = a.2.2 j)
    (i j : Fin s) :
    (Q.submatrix (appendPivotCoordinate eRows i) (appendPivotCoordinate eCols j)).det =
      (squareMinorMatrix Q a).det * pivotSchurResidual Q a eRows eCols i j := by
  let K := squareMinorMatrix Q a
  let B := Q.submatrix a.2.1 (eCols ∘ Sum.inr)
  let C := Q.submatrix (eRows ∘ Sum.inr) a.2.2
  let D := Q.submatrix (eRows ∘ Sum.inr) (eCols ∘ Sum.inr)
  let M := Q.submatrix (appendPivotCoordinate eRows i) (appendPivotCoordinate eCols j)
  have hR (u : Fin a.1.val ⊕ Fin 1) :
      appendPivotCoordinate eRows i (finSumFinEquiv u) = eRows (selectSingleInSum i u) := by
    rcases u with u | u
    · exact append_pivot_coordinate_inl eRows i u
    · exact append_pivot_coordinate_inr eRows i u
  have hC (v : Fin a.1.val ⊕ Fin 1) :
      appendPivotCoordinate eCols j (finSumFinEquiv v) = eCols (selectSingleInSum j v) := by
    rcases v with v | v
    · exact append_pivot_coordinate_inl eCols j v
    · exact append_pivot_coordinate_inr eCols j v
  have hOrder : M.submatrix finSumFinEquiv finSumFinEquiv = borderedBlockEntry K B C D i j := by
    ext u v
    change Q (appendPivotCoordinate eRows i (finSumFinEquiv u))
      (appendPivotCoordinate eCols j (finSumFinEquiv v)) = _
    rw [hR, hC]
    rcases u with u | u <;> rcases v with v | v <;>
      simp [M, K, B, C, D, squareMinorMatrix, borderedBlockEntry,
        selectSingleInSum, hRows, hCols]
  have hEq : M.det = (borderedBlockEntry K B C D i j).det :=
    (Matrix.det_submatrix_equiv_self finSumFinEquiv M).symm.trans (congrArg Matrix.det hOrder)
  exact hEq.trans (bordered_block_entry_det K B C D hDet i j)

theorem pivot_schur_eq_border_ratio_matrix {N s : ℕ} (Q : Matrix (Fin N) (Fin N) ℂ)
    (a : SquareMinorLabel N) (hDet : (squareMinorMatrix Q a).det ≠ 0)
    (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N)
    (hRows : ∀ i, eRows (Sum.inl i) = a.2.1 i) (hCols : ∀ j, eCols (Sum.inl j) = a.2.2 j) :
    pivotSchurResidual Q a eRows eCols =
      pivotBorderRatioMatrix Q a (appendPivotCoordinate eRows) (appendPivotCoordinate eCols) := by
  ext i j
  unfold pivotBorderRatioMatrix
  rw [pivot_border_det_eq_schur_entry Q a hDet eRows eCols hRows hCols]
  field_simp

theorem half_pivot_actual_schur_operator_bound {N s : ℕ} (hN : 0 < N)
    (Q : Matrix (Fin N) (Fin N) ℂ) {weight : ℝ} (hWeight : 0 < weight)
    (a : SquareMinorLabel N) (ha : 1 ≤ weightedSquareMinorScore Q weight a)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val = a.1.val →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (hOrder : a.1.val = N / 2) (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N)
    (hRows : ∀ i, eRows (Sum.inl i) = a.2.1 i) (hCols : ∀ j, eCols (Sum.inl j) = a.2.2 j) :
    ‖pivotSchurResidual Q a eRows eCols‖ ≤ (N : ℝ) ^ 2 * Real.exp (2 * graphLogVolume Q / N) := by
  have hDet := norm_pos_iff.mp (weighted_minor_det_positive Q hWeight a ha)
  rw [pivot_schur_eq_border_ratio_matrix Q a hDet eRows eCols hRows hCols]
  have hDim : a.1.val + s = N := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr eRows
  exact half_pivot_border_ratio_operator_bound hN (by omega) Q hWeight a ha hMax hOrder _ _

end PeriodicBands
