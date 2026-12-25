module

public import PeriodicBands.SelectedRowRestriction

/-! # Selecting any actual row subset decreases rectangular graph volume -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem selectedRowGraphValue_le_insert (D : Matrix ι κ ℂ) (S : Finset ι) (i : ι) :
    selectedRowGraphValue D S ≤ selectedRowGraphValue D (insert i S) := by
  by_cases hi : i ∈ S
  · rw [Finset.insert_eq_of_mem hi]
  · have hQ := (RCLike.nonneg_iff.mp (selectedRowQuadratic_nonneg D S i)).1
    change 0 ≤ (selectedRowQuadratic D S i).re at hQ
    have hLog : 0 ≤ Real.log (1 + (selectedRowQuadratic D S i).re) := Real.log_nonneg (by linarith)
    have hMarginal := selectedRowGraphValue_insert_marginal D hi
    linarith

theorem selectedRowGraphValue_le_union (D : Matrix ι κ ℂ) (S U : Finset ι) :
    selectedRowGraphValue D S ≤ selectedRowGraphValue D (S ∪ U) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    apply ih.trans
    simpa only [Finset.union_insert] using selectedRowGraphValue_le_insert D (S ∪ U) i

theorem selectedRowGraphValue_mono (D : Matrix ι κ ℂ) {S T : Finset ι} (hST : S ⊆ T) :
    selectedRowGraphValue D S ≤ selectedRowGraphValue D T := by
  have h := selectedRowGraphValue_le_union D S T
  rwa [Finset.union_eq_right.mpr hST] at h

theorem rectangular_selected_row_graph_value {w m n : ℕ} (D : Matrix (Fin w) (Fin m) ℂ)
    (I : Finset (Fin w)) (hI : I.card = n) :
    selectedRowGraphValue D I = rectangularGraphLogVolume (D.submatrix (I.orderEmbOfFin hI) id) := by
  have hGram : selectedRowGram D I = 1 + (D.submatrix (I.orderEmbOfFin hI) id).conjTranspose *
      D.submatrix (I.orderEmbOfFin hI) id := by
    ext i j
    simp only [selectedRowGram, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
    congr 1
    exact (sum_ordered_row_restriction I hI (fun k => star (D k i) * D k j)).symm
  rw [rectangularGraphLogVolume_column_gram]
  unfold selectedRowGraphValue
  rw [hGram]

theorem rectangular_full_row_graph_value {w m : ℕ} (D : Matrix (Fin w) (Fin m) ℂ) :
    selectedRowGraphValue D Finset.univ = rectangularGraphLogVolume D := by
  have hGram : selectedRowGram D Finset.univ = 1 + D.conjTranspose * D := by
    ext i j
    simp only [selectedRowGram, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [rectangularGraphLogVolume_column_gram]
  unfold selectedRowGraphValue
  rw [hGram]

theorem rectangular_row_compression_graph_volume_le {w m n : ℕ} (D : Matrix (Fin w) (Fin m) ℂ)
    (I : Finset (Fin w)) (hI : I.card = n) :
    rectangularGraphLogVolume (D.submatrix (I.orderEmbOfFin hI) id) ≤ rectangularGraphLogVolume D := by
  rw [← rectangular_selected_row_graph_value D I hI, ← rectangular_full_row_graph_value D]
  exact selectedRowGraphValue_mono D (Finset.subset_univ I)

end PeriodicBands
