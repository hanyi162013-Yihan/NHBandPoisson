module

public import PeriodicBands.PivotSchurResidual

/-! # Before the size cap, weighted maximality gives a polynomial Schur residual directly -/

@[expose] public section
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

theorem weighted_pivot_below_cap_schur_operator_bound {N s : ℕ}
    (Q : Matrix (Fin N) (Fin N) ℂ) {weight : ℝ} (hWeight : 0 < weight)
    (cap : ℕ) (hCap : cap ≤ N) (a : SquareMinorLabel N)
    (ha : 1 ≤ weightedSquareMinorScore Q weight a) (hBelow : a.1.val < cap)
    (hMax : ∀ b : SquareMinorLabel N, b.1.val ≤ cap →
      weightedSquareMinorScore Q weight b ≤ weightedSquareMinorScore Q weight a)
    (eRows eCols : (Fin a.1.val ⊕ Fin s) ≃ Fin N)
    (hRows : ∀ i, eRows (Sum.inl i) = a.2.1 i) (hCols : ∀ j, eCols (Sum.inl j) = a.2.2 j) :
    ‖pivotSchurResidual Q a eRows eCols‖ ≤ N * weight := by
  have hDet := norm_pos_iff.mp (weighted_minor_det_positive Q hWeight a ha)
  have hEq := pivot_schur_eq_border_ratio_matrix Q a hDet eRows eCols hRows hCols
  have hEntry (i j : Fin s) : ‖pivotSchurResidual Q a eRows eCols i j‖ ≤ weight := by
    rw [hEq]
    simp only [pivotBorderRatioMatrix, norm_div]
    let b : SquareMinorLabel N := ⟨⟨a.1.val + 1, by omega⟩,
      (appendPivotCoordinate eRows i, appendPivotCoordinate eCols j)⟩
    exact weighted_minor_extension_ratio_bound Q hWeight a b ha rfl (hMax b (by dsimp only [b]; omega))
  have hOp := square_operator_le_dimension_mul_entry_bound (pivotSchurResidual Q a eRows eCols)
    hWeight.le hEntry
  have hDim : a.1.val + s = N := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using Fintype.card_congr eRows
  have hs : (s : ℝ) ≤ N := by exact_mod_cast (show s ≤ N by omega)
  exact hOp.trans (mul_le_mul_of_nonneg_right hs hWeight.le)

end PeriodicBands
