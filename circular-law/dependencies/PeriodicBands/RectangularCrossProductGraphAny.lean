module

public import PeriodicBands.BlockShearGraphVolume
public import PeriodicBands.GraphVolumeCoordinateBasics

/-! # Rectangular cross-product graph bounds require no ordering of the dimensions -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem rectangular_cross_product_graph_le_any {w r : ℕ}
    (A : Matrix (Fin w) (Fin r) ℂ) (B : Matrix (Fin r) (Fin w) ℂ) :
    graphLogVolume (A * B) ≤ rectangularGraphLogVolume A + rectangularGraphLogVolume B := by
  letI : LinearOrder (Fin w ⊕ Fin r) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  let U := upperBlockNilpotent A
  let L := (upperBlockNilpotent B.conjTranspose).conjTranspose
  have hProduct : U * L = Matrix.fromBlocks (A * B) 0 0 (0 : Matrix (Fin r) (Fin r) ℂ) := by
    dsimp only [U, L, upperBlockNilpotent]
    rw [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, Matrix.conjTranspose_conjTranspose,
      Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  have h := graphLogVolume_mul_le U L
  rw [hProduct, graph_log_volume_block_diagonal] at h
  have hZero : graphLogVolume (0 : Matrix (Fin r) (Fin r) ℂ) = 0 := by
    rw [graphLogVolume_eq_half_log_gramEnergy]
    simp [gramEnergy]
  rw [hZero, add_zero] at h
  have hAdj : graphLogVolume (upperBlockNilpotent B.conjTranspose).conjTranspose =
      graphLogVolume (upperBlockNilpotent B.conjTranspose) := by
    rw [← rectangularGraphLogVolume_square_eq, rectangular_graph_volume_adjoint, rectangularGraphLogVolume_square_eq]
  dsimp only [U, L] at h
  rw [upper_block_nilpotent_graph_volume, hAdj,
    upper_block_nilpotent_graph_volume, rectangularGraphLogVolume_conjTranspose] at h
  exact h

end PeriodicBands
