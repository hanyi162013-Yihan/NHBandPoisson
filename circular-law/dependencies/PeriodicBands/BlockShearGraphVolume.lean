module

public import PeriodicBands.GraphVolumeAddition
public import PeriodicBands.RectangularVolumeCompensation
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # The graph-volume cost of a block shear is controlled by its off-diagonal block -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

def upperBlockNilpotent {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.fromBlocks 0 X 0 0

def upperBlockShear {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) :
    Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ := Matrix.fromBlocks 1 X 0 1

theorem graph_log_volume_identity {ι : Type*} [Fintype ι] [DecidableEq ι] :
    graphLogVolume (1 : Matrix ι ι ℂ) = (Fintype.card ι : ℝ) * Real.log 2 / 2 := by
  rw [graphLogVolume_eq_half_log_gramEnergy]
  change Real.log (Matrix.det (1 + (1 : Matrix ι ι ℂ).conjTranspose * 1)).re / 2 = _
  rw [Matrix.conjTranspose_one, Matrix.one_mul, show (1 : Matrix ι ι ℂ) + 1 = (2 : ℂ) • 1 from (two_smul ℂ _).symm,
    Matrix.det_smul, Matrix.det_one, mul_one]
  have hRe : ((2 : ℂ) ^ Fintype.card ι).re = (2 : ℝ) ^ Fintype.card ι := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hRe, Real.log_pow]

theorem upper_block_nilpotent_graph_volume {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) :
    graphLogVolume (upperBlockNilpotent X) = rectangularGraphLogVolume X := by
  rw [← rectangularGraphLogVolume_square_eq]
  unfold rectangularGraphLogVolume
  have hGram : 1 + upperBlockNilpotent X * (upperBlockNilpotent X).conjTranspose =
      Matrix.fromBlocks (1 + X * X.conjTranspose) 0 0 (1 : Matrix (Fin q) (Fin q) ℂ) := by
    rw [upperBlockNilpotent, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    simp only [Matrix.conjTranspose_zero, zero_mul, mul_zero, add_zero, zero_add]
    rw [← Matrix.fromBlocks_one (l := Fin p) (m := Fin q), Matrix.fromBlocks_add]
    simp
  rw [hGram, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

theorem upper_block_shear_add_nilpotent {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) :
    upperBlockShear X = 1 + upperBlockNilpotent X := by
  rw [upperBlockShear, upperBlockNilpotent, ← Matrix.fromBlocks_one (l := Fin p) (m := Fin q), Matrix.fromBlocks_add]
  simp

theorem upper_block_shear_inverse {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) :
    (upperBlockShear X)⁻¹ = upperBlockShear (-X) := by
  apply Matrix.inv_eq_right_inv
  simp only [upperBlockShear, Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, neg_add_cancel, Matrix.fromBlocks_one]

theorem upper_block_shear_graph_volume_bound {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) :
    graphLogVolume (upperBlockShear X) ≤ rectangularGraphLogVolume X +
      (3 / 2 : ℝ) * (p + q : ℕ) * Real.log 2 := by
  letI : LinearOrder (Fin p ⊕ Fin q) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
  have h := graphLogVolume_add_le (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) (upperBlockNilpotent X)
  rw [← upper_block_shear_add_nilpotent, graph_log_volume_identity, upper_block_nilpotent_graph_volume] at h
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  nlinarith

theorem upper_block_shear_inverse_graph_volume_bound {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) :
    graphLogVolume (upperBlockShear X)⁻¹ ≤ rectangularGraphLogVolume X +
      (3 / 2 : ℝ) * (p + q : ℕ) * Real.log 2 := by
  rw [upper_block_shear_inverse]
  have h := upper_block_shear_graph_volume_bound (-X)
  simpa only [rectangularGraphLogVolume, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using h

end PeriodicBands
