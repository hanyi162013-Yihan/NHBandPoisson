module

public import PeriodicBands.GraphVolumeRowRetention
public import PeriodicBands.RectangularVolumeCompensation

/-! # Ordered actual row restrictions have the selected graph volume -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

theorem sum_ordered_row_restriction {M : Type*} [AddCommMonoid M]
    (I : Finset ι) {n : ℕ} (hI : I.card = n) (f : ι → M) :
    (∑ i : Fin n, f (I.orderEmbOfFin hI i)) = ∑ i ∈ I, f i := by
  classical
  have h := Equiv.sum_comp (I.orderIsoOfFin hI).toEquiv (fun i : I => f i.val)
  rw [Finset.sum_coe_sort] at h
  exact h

theorem selectedRowGram_eq_restriction_gram (D : Matrix ι ι ℂ) (I : Finset ι) {n : ℕ} (hI : I.card = n) :
    selectedRowGram D I = 1 + (D.submatrix (I.orderEmbOfFin hI) id).conjTranspose *
      D.submatrix (I.orderEmbOfFin hI) id := by
  ext i j
  simp only [selectedRowGram, Matrix.add_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id_eq]
  congr 1
  exact (sum_ordered_row_restriction I hI (fun k => star (D k i) * D k j)).symm

theorem selectedRowGraphValue_eq_restriction_volume (D : Matrix ι ι ℂ) (I : Finset ι) {n : ℕ} (hI : I.card = n) :
    selectedRowGraphValue D I = rectangularGraphLogVolume (D.submatrix (I.orderEmbOfFin hI) id) := by
  rw [rectangularGraphLogVolume_column_gram]
  unfold selectedRowGraphValue
  rw [selectedRowGram_eq_restriction_gram D I hI]

end PeriodicBands
