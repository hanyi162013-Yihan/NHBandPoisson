module

public import PeriodicBands.LowerFrameHeight
public import PeriodicBands.RightInverseGramBound
public import PeriodicBands.InverseGraphVolume
public import PeriodicBands.RectangularColumnPadding

/-! # Actual polar factors and comparison with every left inverse -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

def framePolarFactor {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  CFC.sqrt (Q.conjTranspose * Q)

def framePolarIsometry {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ) : Matrix (Fin n) (Fin r) ℂ :=
  Q * lowerFrameNormalizer Q

theorem framePolarFactor_posDef {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (hQ : (Q.conjTranspose * Q).PosDef) : (framePolarFactor Q).PosDef :=
  (hQ.isStrictlyPositive.sqrt).posDef

theorem framePolarFactor_square {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (hQ : (Q.conjTranspose * Q).PosDef) :
    framePolarFactor Q * framePolarFactor Q = Q.conjTranspose * Q :=
  CFC.sqrt_mul_sqrt_self _ hQ.posSemidef.nonneg

theorem frame_polar_decomposition {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (hQ : (Q.conjTranspose * Q).PosDef) : framePolarIsometry Q * framePolarFactor Q = Q := by
  have hE := framePolarFactor_posDef Q hQ
  change Q * (framePolarFactor Q)⁻¹ * framePolarFactor Q = Q
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hE.isUnit), Matrix.mul_one]

theorem framePolarIsometry_isometry {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (hQ : (Q.conjTranspose * Q).PosDef) : (framePolarIsometry Q).conjTranspose * framePolarIsometry Q = 1 :=
  normalized_lower_frame_isometry Q hQ

theorem frame_polar_factor_graph_volume {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (hQ : (Q.conjTranspose * Q).PosDef) : graphLogVolume (framePolarFactor Q) = rectangularGraphLogVolume Q := by
  rw [graphLogVolume_eq_half_log_gramEnergy, rectangularGraphLogVolume_column_gram]
  unfold BernoulliLinearAlgebra.gramEnergy
  rw [(framePolarFactor_posDef Q hQ).isHermitian, framePolarFactor_square Q hQ]

theorem frame_polar_factor_log_det {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (hQ : (Q.conjTranspose * Q).PosDef) : Real.log ‖(framePolarFactor Q).det‖ = -lowerFrameHeight Q := by
  have hSquare := congrArg Matrix.det (framePolarFactor_square Q hQ)
  rw [Matrix.det_mul] at hSquare
  have hEPos := RCLike.pos_iff.mp (framePolarFactor_posDef Q hQ).det_pos
  have hGPos := RCLike.pos_iff.mp hQ.det_pos
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im] at hEPos hGPos
  have hENorm : ‖(framePolarFactor Q).det‖ = (framePolarFactor Q).det.re := by
    rw [← Complex.re_add_im (framePolarFactor Q).det, hEPos.2]
    simpa using Complex.norm_of_nonneg hEPos.1.le
  have hReal := congrArg Complex.re hSquare
  simp only [Complex.mul_re, hEPos.2, zero_mul, sub_zero] at hReal
  have hLog := congrArg Real.log hReal
  rw [Real.log_mul hEPos.1.ne' hEPos.1.ne'] at hLog
  rw [hENorm]
  unfold lowerFrameHeight
  linarith

theorem inverse_frame_polar_graph_identity {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (hQ : (Q.conjTranspose * Q).PosDef) :
    graphLogVolume (framePolarFactor Q)⁻¹ = rectangularGraphLogVolume Q + lowerFrameHeight Q := by
  rw [inverse_graphLogVolume_identity _ (framePolarFactor_posDef Q hQ).isUnit,
    frame_polar_factor_graph_volume Q hQ, frame_polar_factor_log_det Q hQ]
  ring

theorem left_inverse_column_gram_posDef {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (K : Matrix (Fin r) (Fin n) ℂ) (hK : K * Q = 1) : (Q.conjTranspose * Q).PosDef := by
  have hRight : Q.conjTranspose * K.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hK, Matrix.conjTranspose_one]
  simpa only [Matrix.conjTranspose_conjTranspose] using!
    right_inverse_row_gram_posDef Q.conjTranspose K.conjTranspose hRight

theorem inverse_polar_factor_le_left_inverse_graph {n r : ℕ} (Q : Matrix (Fin n) (Fin r) ℂ)
    (K : Matrix (Fin r) (Fin n) ℂ) (hK : K * Q = 1) :
    graphLogVolume (framePolarFactor Q)⁻¹ ≤ rectangularGraphLogVolume K := by
  have hQ := left_inverse_column_gram_posDef Q K hK
  have hFactor : K * framePolarIsometry Q = (framePolarFactor Q)⁻¹ := by
    change K * (Q * (framePolarFactor Q)⁻¹) = (framePolarFactor Q)⁻¹
    rw [← Matrix.mul_assoc, hK, Matrix.one_mul]
  rw [← rectangularGraphLogVolume_square_eq, ← hFactor]
  exact rectangular_graph_volume_frame_compression K (framePolarIsometry Q) (framePolarIsometry_isometry Q hQ)

end PeriodicBands
