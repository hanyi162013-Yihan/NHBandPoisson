module

public import PeriodicBands.SingularValueWeyl
public import PeriodicBands.SingularValueFiniteSums
public import PeriodicBands.EuclideanBlockPadding

/-! # Actual matrix versions of singular-value Weyl inequalities -/

@[expose] public section
noncomputable section
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem matrix_singular_add_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A B : Matrix ι κ ℂ) (i j : ℕ) :
    matrixSingularValues (A + B) (i + j) ≤ matrixSingularValues A i + matrixSingularValues B j := by
  simp only [matrixSingularValues, map_add]
  exact singular_value_add_le _ _ i j

theorem matrix_singular_mul_le {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ν] (A : Matrix ι κ ℂ) (B : Matrix κ ν ℂ) (i j : ℕ) :
    matrixSingularValues (A * B) (i + j) ≤ matrixSingularValues A i * matrixSingularValues B j := by
  simp only [matrixSingularValues, to_euclidean_lin_mul]
  exact singular_value_comp_le _ _ i j

theorem matrix_singular_neg_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (i : ℕ) : matrixSingularValues (-A) i = matrixSingularValues A i := by
  simp only [matrixSingularValues, map_neg]
  exact singular_values_neg_eq _ i

theorem fromBlocks_singular_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ)
    (C : Matrix κ ι ℂ) (D : Matrix κ κ ℂ) (i j k l : ℕ) :
    matrixSingularValues (Matrix.fromBlocks A B C D) (i + j + k + l) ≤
      matrixSingularValues A i + matrixSingularValues B j +
      matrixSingularValues C k + matrixSingularValues D l := by
  rw [matrixSingularValues, to_euclidean_lin_fromBlocks]
  apply (singular_value_add_le _ _ (i + j + k) l).trans
  apply add_le_add _ (euclidean_matrix_padding_singular_le _ _ D l)
  apply (singular_value_add_le _ _ (i + j) k).trans
  apply add_le_add _ (euclidean_matrix_padding_singular_le _ _ C k)
  exact (singular_value_add_le _ _ i j).trans (add_le_add
    (euclidean_matrix_padding_singular_le _ _ A i) (euclidean_matrix_padding_singular_le _ _ B j))

end PeriodicBands
