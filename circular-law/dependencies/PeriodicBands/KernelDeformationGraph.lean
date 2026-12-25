module

public import PeriodicBands.RectangularRowCompression
public import PeriodicBands.RectangularColumnPadding
public import PeriodicBands.KernelWhiteningGram
public import PeriodicBands.RowPartitionDeterminant

/-! # The kernel deformation pays only the whitened complement volume -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem kernel_deformation_graph_volume_le {w n m : ℕ} (hm : m ≤ w)
    (D : Matrix (Fin w) (Fin w) ℂ) (I : Finset (Fin w)) (hI : I.card = n)
    (Z : Matrix (Fin n) (Fin w) ℂ) (Q : Matrix (Fin w) (Fin m) ℂ)
    (hQ : Q.conjTranspose * Q = 1)
    (hKernel : (Z + D.submatrix (I.orderEmbOfFin hI) id) * Q = 0) :
    rectangularGraphLogVolume ((D.submatrix (orderedComplementEmbedding I hI) id) * Q) ≤
      graphLogVolume (whitenedComplement D I) + (m : ℝ) / 2 * Real.log 2 + (∑ i, ∑ j, ‖Z i j‖ ^ 2) / 2 := by
  let E := rowGraphWhitening D I
  let C := whitenedComplement D I
  let B := rowSubsetMatrix D Iᶜ
  let cRows := orderedComplementEmbedding I hI
  have hE : E.PosDef := rowGraphWhitening_posDef D I
  have hUnit : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det _).mp hE.isUnit
  have hRE : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E hUnit
  have hFactor : C * (E * Q) = B * Q := by
    change (B * E⁻¹) * (E * Q) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc E⁻¹ E Q, hRE, Matrix.one_mul]
  have hSquare : E * E = 1 + (D.submatrix (I.orderEmbOfFin hI) id).conjTranspose *
      D.submatrix (I.orderEmbOfFin hI) id := by
    rw [rowGraphWhitening_square, selectedRowGram_eq_restriction_gram D I hI]
  have hEQ := kernel_whitening_graph_volume_bound E Z _ Q hE.isHermitian hSquare hQ hKernel
  have hProduct := rectangular_graph_volume_square_left_mul hm C (E * Q)
  rw [hFactor] at hProduct
  have hIc : Iᶜ.card = w - n := by rw [Finset.card_compl, Fintype.card_fin, hI]
  have hCompression := rectangular_row_compression_graph_volume_le (B * Q) Iᶜ hIc
  change rectangularGraphLogVolume ((B * Q).submatrix cRows id) ≤ rectangularGraphLogVolume (B * Q) at hCompression
  have hRows : (B * Q).submatrix cRows id = (D.submatrix cRows id) * Q := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, id_eq]
    apply Finset.sum_congr rfl
    intro k _
    have hMem : cRows i ∈ Iᶜ := Finset.orderEmbOfFin_mem _ _ i
    simp only [B, rowSubsetMatrix, hMem, ite_true]
  rw [hRows] at hCompression
  change rectangularGraphLogVolume ((D.submatrix cRows id) * Q) ≤ _
  dsimp only [C] at hProduct
  linarith

end PeriodicBands
