module

public import PeriodicBands.MatrixReindexSingularValues
public import PeriodicBands.RectangularGraphSingularLog
public import PeriodicBands.GraphVolumeCoordinateCompression

/-! # Arbitrary row and column coordinate restrictions decrease rectangular graph volume -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

theorem rectangular_embedding_graph_volume_le {ι ι' κ κ' : Type*}
    [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    [DecidableEq ι] [DecidableEq ι'] [DecidableEq κ] [DecidableEq κ']
    (r : ι ↪ ι') (c : κ ↪ κ') (A : Matrix ι' κ' ℂ) :
    rectangularGraphLogVolume (A.submatrix r c) ≤ rectangularGraphLogVolume A := by
  have hCard : Fintype.card κ ≤ Fintype.card κ' := Fintype.card_le_of_injective c c.injective
  have hLog (j : ℕ) : Real.log (1 + matrixSingularValues (A.submatrix r c) j ^ 2) ≤
      Real.log (1 + matrixSingularValues A j ^ 2) :=
    Real.log_le_log (by positivity) (add_le_add le_rfl
      (pow_le_pow_left₀ ((A.submatrix r c).toEuclideanLin.singularValues_nonneg j)
        (matrix_submatrix_embedding_singular_le r c A j) 2))
  have hOne := Finset.sum_le_sum (s := Finset.univ)
    (fun (j : Fin (Fintype.card κ)) _ => hLog j.val)
  have hTwo := nonnegative_sum_injective_le (Fin.castLE hCard) (Fin.castLE_injective hCard)
    (fun j : Fin (Fintype.card κ') => Real.log (1 + matrixSingularValues A j.val ^ 2))
    (fun j => Real.log_nonneg (by nlinarith [sq_nonneg (matrixSingularValues A j.val)]))
  rw [rectangularGraphLogVolume_singular_sum, rectangularGraphLogVolume_singular_sum]
  exact div_le_div_of_nonneg_right (hOne.trans hTwo) (by norm_num : (0 : ℝ) ≤ 2)

end PeriodicBands
