module

public import PeriodicBands.ChronologicalResidualEntries
public import PeriodicBands.OrthonormalTriangularDeterminant

/-! # The exact actual-row determinant product under positive chronological tests -/

@[expose] public section
noncomputable section
open scoped BigOperators ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem chronological_row_determinant_norm {Ω : Type*} {w : ℕ}
    (row : ℕ → Ω → EuclideanSpace ℂ (Fin w)) (x : Fin w → Ω)
    (hPositive : ∀ i : Fin w, 0 < ‖chronologicalRowResidual row i.val
      (finiteHistoryPrefix (Nat.succ_le_of_lt i.isLt) x)‖) :
    ‖Matrix.det (fun i j : Fin w => (row i.val (x i)) j)‖ =
      ∏ i : Fin w, ‖chronologicalRowResidual row i.val (finiteHistoryPrefix (Nat.succ_le_of_lt i.isLt) x)‖ := by
  have hNorms : ∀ i, 0 < chronologicalResidualNorms row w x i := by
    intro i
    rw [chronologicalResidualNorms_entry]
    exact hPositive i
  have hGood := chronologicalNondegenerate_of_positive_residual_norms row w x hNorms
  have h := orthonormal_triangular_row_determinant_norm (chronologicalUnitVectors row w x)
    (fun i => row i.val (x i)) (chronologicalUnitVectors_orthonormal row w x hGood)
    (fun i j hij => chronologicalUnitVectors_triangular row w x i j hij)
  apply h.trans
  apply Finset.prod_congr rfl
  intro i _
  rw [chronologicalUnitVectors_diagonal, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hNorms i).le,
    chronologicalResidualNorms_entry]

end PeriodicBands
