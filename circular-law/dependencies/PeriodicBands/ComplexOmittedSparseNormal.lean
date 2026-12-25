module

public import PeriodicBands.ComplexPhysicalRow
public import PeriodicBands.OmittedSparseNormal

/-! # An actual complex omitted-row kernel has a large-coordinate unit normal -/

@[expose] public section
noncomputable section
open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def omittedComplexPhysicalMatrix {n w : ℕ} (s : ℝ) (θ : Fin (n + 1) → Fin w → ℂ)
    (D : Matrix (Fin (n + 1)) (Fin w) ℂ) (i : Fin (n + 1)) (y : Fin n → Fin w → ℂ) :
    Matrix (Fin n) (Fin w) ℂ :=
  complexPhysicalMatrix s (fun j => θ (i.succAbove j)) (D.submatrix i.succAbove id) y

theorem omitted_complex_physical_sparse_large_normal {n w k : ℕ} (hn : n < w)
    (s : ℝ) (θ : Fin (n + 1) → Fin w → ℂ) (D : Matrix (Fin (n + 1)) (Fin w) ℂ)
    (i : Fin (n + 1)) (y : Fin n → Fin w → ℂ) {γ M : ℝ} (hγ : 0 < γ) (hM : 0 ≤ M)
    (hSparse : SparseImageLowerBound ((omittedComplexPhysicalMatrix s θ D i y).toEuclideanLin.toContinuousLinearMap) k γ)
    (hNorm : ‖omittedComplexPhysicalMatrix s θ D i y‖ ≤ M) :
    LargeCoordinateNormal
      (1 - omittedRowProjection (fun j => complexPhysicalRow s (θ j) (D j)) i y)
      (sparseNormalScale w γ M) k := by
  have hw : 0 < w := by omega
  let row := fun j => complexPhysicalRow s (θ j) (D j)
  let A := omittedComplexPhysicalMatrix s θ D i y
  let Q := omittedRowProjection row i y
  have hQ : IsStarProjection Q := omittedRowProjection_is_projection row i y
  apply row_kernel_bounds_give_large_coordinate_normal A Q hQ
  · intro j
    change Q (row (i.succAbove j) (y j)) = row (i.succAbove j) (y j)
    exact omittedRowProjection_fixes_other_row row i y j
  · exact lt_of_lt_of_le (by omega : 0 < w - n) (omittedRowProjection_complement_finrank row i y)
  · intro u hu hKer
    have hMapKer : A.toEuclideanLin.toContinuousLinearMap u = 0 := by
      ext j
      exact congrFun hKer j
    have hNormMap : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ M := hNorm
    exact near_kernel_unit_large_coordinates_explicit hw A.toEuclideanLin.toContinuousLinearMap
      hγ hM hSparse hNormMap u hu (by rw [hMapKer]; simp; positivity)

end PeriodicBands
