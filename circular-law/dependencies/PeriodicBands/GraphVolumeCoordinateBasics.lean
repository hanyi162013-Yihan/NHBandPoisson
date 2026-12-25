module

public import PeriodicBands.RectangularGraphComparison
public import PeriodicBands.BlockShearGraphVolume

/-! # Graph volume under independent coordinate orderings and block diagonals -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

theorem rectangular_graph_volume_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℂ) :
    rectangularGraphLogVolume A.conjTranspose = rectangularGraphLogVolume A := by
  unfold rectangularGraphLogVolume
  rw [Matrix.conjTranspose_conjTranspose, Matrix.det_one_add_mul_comm A.conjTranspose A]

theorem rectangular_graph_volume_column_equiv {ι κ ν : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν] [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (A : Matrix ι κ ℂ) (e : ν ≃ κ) :
    rectangularGraphLogVolume (A.submatrix id e) = rectangularGraphLogVolume A := by
  rw [← rectangular_graph_volume_adjoint (A.submatrix id e), Matrix.conjTranspose_submatrix,
    rectangular_graph_volume_row_equiv, rectangular_graph_volume_adjoint]

theorem graph_log_volume_reindex_equivs {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι ℂ) (rows cols : κ ≃ ι) :
    graphLogVolume (A.submatrix rows cols) = graphLogVolume A := by
  have hMat : A.submatrix rows cols = (A.submatrix rows id).submatrix id cols := rfl
  rw [← rectangularGraphLogVolume_square_eq, hMat, rectangular_graph_volume_column_equiv,
    rectangular_graph_volume_row_equiv, rectangularGraphLogVolume_square_eq]

theorem block_diagonal_graph_energy {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℂ)
    (D : Matrix (Fin q) (Fin q) ℂ) :
    gramEnergy (Matrix.fromBlocks A 0 0 D) = gramEnergy A * gramEnergy D := by
  have hGram : 1 + (Matrix.fromBlocks A 0 0 D).conjTranspose * Matrix.fromBlocks A 0 0 D =
      Matrix.fromBlocks (1 + A.conjTranspose * A) 0 0 (1 + D.conjTranspose * D) := by
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    rw [← Matrix.fromBlocks_one (l := Fin p) (m := Fin q), Matrix.fromBlocks_add]
    simp
  have hA := RCLike.pos_iff.mp (det_one_add_gram_pos A)
  have hD := RCLike.pos_iff.mp (det_one_add_gram_pos D)
  unfold gramEnergy
  rw [hGram, Matrix.det_fromBlocks_zero₂₁, Complex.mul_re]
  simp only [RCLike.im_eq_complex_im] at hA hD
  rw [hA.2, hD.2, zero_mul, sub_zero]

theorem graph_log_volume_block_diagonal {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℂ)
    (D : Matrix (Fin q) (Fin q) ℂ) :
    graphLogVolume (Matrix.fromBlocks A 0 0 D) = graphLogVolume A + graphLogVolume D := by
  rw [graphLogVolume_eq_half_log_gramEnergy, block_diagonal_graph_energy,
    Real.log_mul (gramEnergy_pos A).ne' (gramEnergy_pos D).ne',
    graphLogVolume_eq_half_log_gramEnergy, graphLogVolume_eq_half_log_gramEnergy]
  ring

end PeriodicBands
