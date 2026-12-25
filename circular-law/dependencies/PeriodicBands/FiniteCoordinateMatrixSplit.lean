module

public import PeriodicBands.ScalarFiniteTrajectoryFrame

/-! # Exact initial/generated coordinate splitting of finite matrix products -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

theorem finite_coordinate_matrix_mul_split {ι κ : Type*} [Fintype ι] [Fintype κ] {d n : ℕ}
    (A : Matrix ι (Fin (d + n)) ℂ) (B : Matrix (Fin (d + n)) κ ℂ) :
    A * B = A.submatrix id (Fin.castAdd n) * B.submatrix (Fin.castAdd n) id +
      A.submatrix id (Fin.natAdd d) * B.submatrix (Fin.natAdd d) id := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.submatrix_apply, id_eq]
  exact Fin.sum_univ_add _

end PeriodicBands
