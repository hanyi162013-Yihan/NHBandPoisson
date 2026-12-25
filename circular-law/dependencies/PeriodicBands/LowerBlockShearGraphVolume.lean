module

public import PeriodicBands.GraphVolumeCoordinateBasics

/-! # The lower elimination shear has the same linear graph cost as the upper shear -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

def lowerBlockShear {p q : ℕ} (Y : Matrix (Fin q) (Fin p) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.fromBlocks 1 0 Y 1

theorem lower_block_shear_swapped_upper {p q : ℕ} (Y : Matrix (Fin q) (Fin p) ℂ) :
    lowerBlockShear Y = (upperBlockShear Y).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> rfl

theorem lower_block_shear_graph_volume {p q : ℕ} (Y : Matrix (Fin q) (Fin p) ℂ) :
    graphLogVolume (lowerBlockShear Y) = graphLogVolume (upperBlockShear Y) := by
  rw [lower_block_shear_swapped_upper, graph_log_volume_reindex_equivs]

theorem lower_block_shear_inverse {p q : ℕ} (Y : Matrix (Fin q) (Fin p) ℂ) :
    (lowerBlockShear Y)⁻¹ = lowerBlockShear (-Y) := by
  apply Matrix.inv_eq_right_inv
  simp only [lowerBlockShear, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, add_neg_cancel, neg_add_cancel, Matrix.fromBlocks_one]

theorem lower_block_shear_graph_volume_bound {p q : ℕ} (Y : Matrix (Fin q) (Fin p) ℂ) :
    graphLogVolume (lowerBlockShear Y) ≤ rectangularGraphLogVolume Y +
      (3 / 2 : ℝ) * (p + q : ℕ) * Real.log 2 := by
  rw [lower_block_shear_graph_volume]
  simpa only [Nat.add_comm] using upper_block_shear_graph_volume_bound Y

theorem lower_block_shear_inverse_graph_volume_bound {p q : ℕ} (Y : Matrix (Fin q) (Fin p) ℂ) :
    graphLogVolume (lowerBlockShear Y)⁻¹ ≤ rectangularGraphLogVolume Y +
      (3 / 2 : ℝ) * (p + q : ℕ) * Real.log 2 := by
  rw [lower_block_shear_inverse]
  simpa only [rectangularGraphLogVolume, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using
    lower_block_shear_graph_volume_bound (-Y)

end PeriodicBands
