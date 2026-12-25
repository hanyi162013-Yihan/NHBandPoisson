module

public import PeriodicBands.FrameNoiseEnergy
public import PeriodicBands.SelectedRowRestriction
public import PeriodicBands.GraphVolumeShift

/-! # The kernel whitening identity and its noise-energy graph budget -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem rectangular_graph_volume_energy_le {n m : ℕ} (Y : Matrix (Fin n) (Fin m) ℂ) :
    rectangularGraphLogVolume Y ≤ (∑ i, ∑ j, ‖Y i j‖ ^ 2) / 2 := by
  have hH := Matrix.posSemidef_conjTranspose_mul_self Y
  have hPositive := (RCLike.pos_iff.mp (Matrix.PosDef.one.add_posSemidef hH).det_pos).1
  change 0 < (1 + Y.conjTranspose * Y).det.re at hPositive
  have hLog := Real.log_le_log hPositive (positive_det_one_add_le_exp_trace _ hH)
  rw [Real.log_exp, rectangular_gram_trace_energy] at hLog
  rw [rectangularGraphLogVolume_column_gram]
  linarith

theorem kernel_whitening_gram_identity {n w m : ℕ}
    (E : Matrix (Fin w) (Fin w) ℂ) (Z D : Matrix (Fin n) (Fin w) ℂ) (Q : Matrix (Fin w) (Fin m) ℂ)
    (hStar : E.conjTranspose = E) (hSquare : E * E = 1 + D.conjTranspose * D)
    (hQ : Q.conjTranspose * Q = 1) (hKernel : (Z + D) * Q = 0) :
    (E * Q).conjTranspose * (E * Q) = 1 + (Z * Q).conjTranspose * (Z * Q) := by
  have hSum : Z * Q + D * Q = 0 := by rw [← Matrix.add_mul, hKernel]
  have hDQ : D * Q = -(Z * Q) := by
    calc
      _ = (Z * Q + D * Q) - Z * Q := by abel
      _ = -(Z * Q) := by rw [hSum, zero_sub]
  calc
    _ = Q.conjTranspose * (E * E) * Q := by
      rw [Matrix.conjTranspose_mul, hStar]
      simp only [Matrix.mul_assoc]
    _ = Q.conjTranspose * (1 + D.conjTranspose * D) * Q := by rw [hSquare]
    _ = Q.conjTranspose * Q + (D * Q).conjTranspose * (D * Q) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, Matrix.conjTranspose_mul]
      congr 1
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hQ, hDQ, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

theorem rectangular_graph_volume_of_one_gram {w n m : ℕ}
    (X : Matrix (Fin w) (Fin m) ℂ) (Y : Matrix (Fin n) (Fin m) ℂ)
    (hGram : X.conjTranspose * X = 1 + Y.conjTranspose * Y) :
    rectangularGraphLogVolume X ≤ (m : ℝ) / 2 * Real.log 2 + rectangularGraphLogVolume Y := by
  let H := Y.conjTranspose * Y
  have hH : H.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self Y
  have hExpand : (1 : Matrix (Fin m) (Fin m) ℂ) + (1 + H) = (2 : ℂ) • 1 + H := by
    rw [two_smul ℂ]
    abel
  have hPositive := (RCLike.pos_iff.mp
    (Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_conjTranspose_mul_self X)).det_pos).1
  change 0 < (1 + X.conjTranspose * X).det.re at hPositive
  rw [hGram] at hPositive
  change 0 < (1 + (1 + H)).det.re at hPositive
  rw [hExpand] at hPositive
  have hBase := (RCLike.pos_iff.mp (Matrix.PosDef.one.add_posSemidef hH).det_pos).1
  change 0 < (1 + H).det.re at hBase
  have hLog := Real.log_le_log hPositive (positive_det_two_one_add_le H hH)
  rw [Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 2) _).ne' hBase.ne', Real.log_pow] at hLog
  rw [rectangularGraphLogVolume_column_gram, rectangularGraphLogVolume_column_gram, hGram]
  change Real.log (1 + (1 + H)).det.re / 2 ≤ (m : ℝ) / 2 * Real.log 2 + Real.log (1 + H).det.re / 2
  rw [hExpand]
  simp only [Fintype.card_fin] at hLog
  linarith

theorem kernel_whitening_graph_volume_bound {n w m : ℕ}
    (E : Matrix (Fin w) (Fin w) ℂ) (Z D : Matrix (Fin n) (Fin w) ℂ) (Q : Matrix (Fin w) (Fin m) ℂ)
    (hStar : E.conjTranspose = E) (hSquare : E * E = 1 + D.conjTranspose * D)
    (hQ : Q.conjTranspose * Q = 1) (hKernel : (Z + D) * Q = 0) :
    rectangularGraphLogVolume (E * Q) ≤ (m : ℝ) / 2 * Real.log 2 + (∑ i, ∑ j, ‖Z i j‖ ^ 2) / 2 := by
  have hGram := kernel_whitening_gram_identity E Z D Q hStar hSquare hQ hKernel
  apply (rectangular_graph_volume_of_one_gram (E * Q) (Z * Q) hGram).trans
  apply add_le_add le_rfl
  exact (rectangular_graph_volume_energy_le (Z * Q)).trans
    (div_le_div_of_nonneg_right (orthonormal_frame_noise_energy_le Z Q hQ) (by norm_num : (0 : ℝ) ≤ 2))

end PeriodicBands
