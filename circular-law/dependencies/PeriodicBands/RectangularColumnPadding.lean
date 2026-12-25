module

public import PeriodicBands.RectangularRowPadding

/-! # Rectangular graph volume under a square left factor -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem rectangularGraphLogVolume_conjTranspose {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℂ) :
    rectangularGraphLogVolume A.conjTranspose = rectangularGraphLogVolume A := by
  unfold rectangularGraphLogVolume
  rw [Matrix.conjTranspose_conjTranspose, Matrix.det_one_add_mul_comm A.conjTranspose A]

theorem graphLogVolume_conjTranspose {w : ℕ} (A : Matrix (Fin w) (Fin w) ℂ) :
    graphLogVolume A.conjTranspose = graphLogVolume A := by
  rw [← rectangularGraphLogVolume_square_eq, rectangularGraphLogVolume_conjTranspose,
    rectangularGraphLogVolume_square_eq]

def padRectangularColumns {w m : ℕ} (A : Matrix (Fin w) (Fin m) ℂ) : Matrix (Fin w) (Fin w) ℂ :=
  (padRectangularRows A.conjTranspose).conjTranspose

theorem padRectangularColumns_graphLogVolume {w m : ℕ} (h : m ≤ w) (A : Matrix (Fin w) (Fin m) ℂ) :
    graphLogVolume (padRectangularColumns A) = rectangularGraphLogVolume A := by
  rw [padRectangularColumns, graphLogVolume_conjTranspose, padRectangularRows_graphLogVolume h,
    rectangularGraphLogVolume_conjTranspose]

theorem padRectangularRows_mul_right {m w : ℕ} (A : Matrix (Fin m) (Fin w) ℂ) (B : Matrix (Fin w) (Fin w) ℂ) :
    padRectangularRows (A * B) = padRectangularRows A * B := by
  ext i j
  by_cases hi : i.val < m <;> simp [padRectangularRows, Matrix.mul_apply, hi]

theorem padRectangularColumns_mul_left {w m : ℕ} (C : Matrix (Fin w) (Fin w) ℂ) (A : Matrix (Fin w) (Fin m) ℂ) :
    padRectangularColumns (C * A) = C * padRectangularColumns A := by
  rw [padRectangularColumns, Matrix.conjTranspose_mul, padRectangularRows_mul_right,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rfl

theorem rectangular_graph_volume_square_left_mul {w m : ℕ} (hm : m ≤ w)
    (C : Matrix (Fin w) (Fin w) ℂ) (A : Matrix (Fin w) (Fin m) ℂ) :
    rectangularGraphLogVolume (C * A) ≤ graphLogVolume C + rectangularGraphLogVolume A := by
  rw [← padRectangularColumns_graphLogVolume hm (C * A), padRectangularColumns_mul_left]
  have h := graphLogVolume_mul_le C (padRectangularColumns A)
  rwa [padRectangularColumns_graphLogVolume hm] at h

end PeriodicBands
