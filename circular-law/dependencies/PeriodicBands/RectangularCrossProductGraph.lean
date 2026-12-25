module

public import PeriodicBands.RectangularGraphComparison

/-! # Actual low-rank rectangular factorizations have additive graph costs -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

theorem padRectangularColumns_castLE {w r : ℕ} (h : r ≤ w) (A : Matrix (Fin w) (Fin r) ℂ)
    (i : Fin w) (j : Fin r) : padRectangularColumns A i (j.castLE h) = A i j := by
  simp [padRectangularColumns, Matrix.conjTranspose_apply, padRectangularRows, j.isLt]

theorem padded_rectangular_cross_product {w r : ℕ} (h : r ≤ w)
    (A : Matrix (Fin w) (Fin r) ℂ) (B : Matrix (Fin r) (Fin w) ℂ) :
    padRectangularColumns A * padRectangularRows B = A * B := by
  ext i j
  simp only [Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro k hk
    rw [padRectangularRows_outside_range h B k hk j, mul_zero]
  · intro k
    rw [padRectangularColumns_castLE, padRectangularRows_castLE]

theorem rectangular_cross_product_graph_le {w r : ℕ} (h : r ≤ w)
    (A : Matrix (Fin w) (Fin r) ℂ) (B : Matrix (Fin r) (Fin w) ℂ) :
    graphLogVolume (A * B) ≤ rectangularGraphLogVolume A + rectangularGraphLogVolume B := by
  rw [← padded_rectangular_cross_product h A B]
  have hProduct := graphLogVolume_mul_le (padRectangularColumns A) (padRectangularRows B)
  simpa only [padRectangularColumns_graphLogVolume h, padRectangularRows_graphLogVolume h] using! hProduct

theorem isometric_left_factor_graph_le {w r k : ℕ} (U : Matrix (Fin w) (Fin r) ℂ)
    (hU : U.conjTranspose * U = 1) (A : Matrix (Fin r) (Fin k) ℂ) :
    rectangularGraphLogVolume (U * A) ≤ rectangularGraphLogVolume A := by
  apply rectangular_graph_volume_norm_domination
  intro x
  rw [to_euclidean_lin_mul, LinearMap.comp_apply]
  exact (orthonormal_frame_euclidean_norm U hU (A.toEuclideanLin x)).le

theorem isometric_rectangular_product_graph_le {w r : ℕ} (h : r ≤ w)
    (U : Matrix (Fin w) (Fin r) ℂ) (hU : U.conjTranspose * U = 1)
    (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin w) ℂ) :
    graphLogVolume (U * A * B) ≤ graphLogVolume A + rectangularGraphLogVolume B := by
  have hProduct := rectangular_cross_product_graph_le h (U * A) B
  have hIso := isometric_left_factor_graph_le U hU A
  rw [rectangularGraphLogVolume_square_eq] at hIso
  exact hProduct.trans (add_le_add hIso (le_refl _))

theorem rectangular_graph_volume_square_right_mul {w r : ℕ} (h : r ≤ w)
    (A : Matrix (Fin r) (Fin w) ℂ) (B : Matrix (Fin w) (Fin w) ℂ) :
    rectangularGraphLogVolume (A * B) ≤ rectangularGraphLogVolume A + graphLogVolume B := by
  rw [← rectangularGraphLogVolume_conjTranspose, Matrix.conjTranspose_mul]
  have hProduct := rectangular_graph_volume_square_left_mul h B.conjTranspose A.conjTranspose
  simpa only [rectangularGraphLogVolume_conjTranspose, graphLogVolume_conjTranspose, add_comm] using! hProduct

end PeriodicBands
