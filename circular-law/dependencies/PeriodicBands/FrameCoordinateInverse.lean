module

public import PeriodicBands.FrameCoordinateMinor
public import PeriodicBands.InverseGraphVolume
public import PeriodicBands.RectangularRowCompression

/-! # A coordinate chart of the kernel frame has inverse graph cost O(w) -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem ordered_row_restriction_graph_volume_le {w m n : ℕ}
    (A : Matrix (Fin w) (Fin m) ℂ) (c : Fin n ↪o Fin w) :
    rectangularGraphLogVolume (A.submatrix c id) ≤ rectangularGraphLogVolume A := by
  classical
  let I := Finset.univ.image c
  have hCard : I.card = n := by simp [I, Finset.card_image_of_injective _ c.injective]
  have hUnique : c = I.orderEmbOfFin hCard := Finset.orderEmbOfFin_unique' hCard (fun i => by simp [I])
  have h := rectangular_row_compression_graph_volume_le A I hCard
  rwa [← hUnique] at h

theorem orthonormal_frame_graph_volume {w m : ℕ} (Q : Matrix (Fin w) (Fin m) ℂ)
    (hQ : Q.conjTranspose * Q = 1) : rectangularGraphLogVolume Q = (m : ℝ) / 2 * Real.log 2 := by
  rw [rectangularGraphLogVolume_column_gram, hQ]
  have hTwo : (1 : Matrix (Fin m) (Fin m) ℂ) + 1 = (2 : ℂ) • 1 := (two_smul ℂ _).symm
  rw [hTwo, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hRe : ((2 : ℂ) ^ m).re = (2 : ℝ) ^ m := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num, ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [hRe, Real.log_pow]
  ring

theorem orthonormal_frame_has_controlled_coordinate_inverse {w m : ℕ}
    (Q : Matrix (Fin w) (Fin m) ℂ) (hQ : Q.conjTranspose * Q = 1) :
    ∃ c : Fin m ↪o Fin w, IsUnit (Q.submatrix c id) ∧
      Real.exp (-(Real.log 2 / 2) * w) ≤ ‖(Q.submatrix c id).det‖ ∧
      graphLogVolume (Q.submatrix c id)⁻¹ ≤ (w : ℝ) * Real.log 2 := by
  obtain ⟨c, hCut⟩ := orthonormal_frame_has_large_coordinate_minor Q hQ
  have hNorm : 0 < ‖(Q.submatrix c id).det‖ := lt_of_lt_of_le (Real.exp_pos _) hCut
  have hDet : IsUnit (Q.submatrix c id).det := isUnit_iff_ne_zero.mpr (norm_ne_zero_iff.mp hNorm.ne')
  have hUnit : IsUnit (Q.submatrix c id) := (Matrix.isUnit_iff_isUnit_det _).mpr hDet
  refine ⟨c, hUnit, hCut, ?_⟩
  have hVolume : graphLogVolume (Q.submatrix c id) ≤ (m : ℝ) / 2 * Real.log 2 := by
    rw [← rectangularGraphLogVolume_square_eq]
    exact (ordered_row_restriction_graph_volume_le Q c).trans_eq (orthonormal_frame_graph_volume Q hQ)
  have hLog := Real.log_le_log (Real.exp_pos _) hCut
  rw [Real.log_exp] at hLog
  have hDim : (m : ℝ) ≤ w := by
    exact_mod_cast (show m ≤ w by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective c c.injective)
  have hLog2 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  have hDimLog := mul_le_mul_of_nonneg_right hDim hLog2
  rw [inverse_graphLogVolume_identity _ hUnit]
  nlinarith

end PeriodicBands
