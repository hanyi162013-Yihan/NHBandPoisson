module

public import PeriodicBands.FrameExteriorCoordinates

/-! # Cleared exterior norm/overlap loss equals the actual Gram-log ratio -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra
open scoped BigOperators ComplexOrder ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

theorem compound_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (r : ℕ) (T : Matrix ι ι ℂ) : compound r T.conjTranspose = (compound r T).conjTranspose := by
  ext I J
  simp only [compound_apply, Matrix.conjTranspose_apply, rectangular_minor_adjoint]

theorem matrix_smul_euclidean_action {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (a : ℂ) (A : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) :
    (a • A).toEuclideanLin x = a • A.toEuclideanLin x := by
  have hMap : (a • A).toEuclideanLin = a • A.toEuclideanLin := by
    simp only [Matrix.toEuclideanLin_eq_toLin_orthonormal, map_smul]
  rw [hMap, LinearMap.smul_apply]

def clearedExteriorFrameOperator {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    (a : ℂ) (r : ℕ) (T : Matrix ι ι ℂ) : Matrix (Set.powersetCard ι r) (Set.powersetCard ι r) ℂ :=
  a • compound r T

theorem cleared_exterior_frame_adjoint_action {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {r : ℕ} (a : ℂ) (T : Matrix ι ι ℂ) (W : Matrix ι (Fin r) ℂ) :
    (clearedExteriorFrameOperator a r T).conjTranspose.toEuclideanLin (frameExteriorVector W) =
      star a • frameExteriorVector (T.conjTranspose * W) := by
  rw [clearedExteriorFrameOperator, Matrix.conjTranspose_smul, ← compound_conjTranspose,
    matrix_smul_euclidean_action, compound_frame_exterior_vector]

theorem cleared_exterior_frame_overlap {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {r : ℕ} (a : ℂ) (T : Matrix ι ι ℂ) (V W : Matrix ι (Fin r) ℂ) :
    inner ℂ (frameExteriorVector W)
      ((clearedExteriorFrameOperator a r T).toEuclideanLin (frameExteriorVector V)) =
      a * (W.conjTranspose * T * V).det := by
  rw [clearedExteriorFrameOperator, matrix_smul_euclidean_action, compound_frame_exterior_vector,
    inner_smul_right, frame_exterior_inner_det, ← Matrix.mul_assoc]

def clearedExteriorFrameLoss {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {r : ℕ} (a : ℂ) (T : Matrix ι ι ℂ) (V W : Matrix ι (Fin r) ℂ) : ℝ :=
  Real.log (‖(clearedExteriorFrameOperator a r T).conjTranspose.toEuclideanLin (frameExteriorVector W)‖ ^ 2) -
    Real.log (‖inner ℂ (frameExteriorVector W)
      ((clearedExteriorFrameOperator a r T).toEuclideanLin (frameExteriorVector V))‖ ^ 2)

theorem cleared_exterior_frame_loss_gram_identity {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {r : ℕ} (a : ℂ) (T : Matrix ι ι ℂ) (V W : Matrix ι (Fin r) ℂ)
    (ha : a ≠ 0) (hY : ((T.conjTranspose * W).conjTranspose * (T.conjTranspose * W)).PosDef)
    (hOverlap : (W.conjTranspose * T * V).det ≠ 0) :
    clearedExteriorFrameLoss a T V W =
      2 * (frameGramLogVolume (T.conjTranspose * W) - Real.log ‖(W.conjTranspose * T * V).det‖) := by
  have haNorm : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hYNorm : 0 < ‖frameExteriorVector (T.conjTranspose * W)‖ := by
    have hSq := frame_exterior_norm_square (T.conjTranspose * W)
    have hPos : 0 < ((T.conjTranspose * W).conjTranspose * (T.conjTranspose * W)).det.re :=
      (RCLike.pos_iff.mp hY.det_pos).1
    nlinarith [norm_nonneg (frameExteriorVector (T.conjTranspose * W))]
  have hOverlapNorm : 0 < ‖(W.conjTranspose * T * V).det‖ := norm_pos_iff.mpr hOverlap
  unfold clearedExteriorFrameLoss
  rw [cleared_exterior_frame_adjoint_action, cleared_exterior_frame_overlap, norm_smul, norm_star,
    norm_mul, Real.log_pow, Real.log_pow,
    Real.log_mul haNorm.ne' hYNorm.ne', Real.log_mul haNorm.ne' hOverlapNorm.ne',
    frame_exterior_log_norm _ hY]
  norm_num only [Nat.cast_ofNat]
  ring

theorem cleared_exterior_frame_loss_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
    {r : ℕ} (a : ℂ) (T : Matrix ι ι ℂ) (V W : Matrix ι (Fin r) ℂ)
    (ha : a ≠ 0) (hY : ((T.conjTranspose * W).conjTranspose * (T.conjTranspose * W)).PosDef)
    (hV : V.conjTranspose * V = 1) (hOverlap : (W.conjTranspose * T * V).det ≠ 0) :
    0 ≤ clearedExteriorFrameLoss a T V W := by
  rw [cleared_exterior_frame_loss_gram_identity a T V W ha hY hOverlap]
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  have hProduct : (T.conjTranspose * W).conjTranspose * V = W.conjTranspose * T * V := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have h := frame_overlap_log_ratio_nonneg (T.conjTranspose * W) V hY hV (by rw [hProduct]; exact hOverlap)
  rwa [hProduct] at h

end PeriodicBands
