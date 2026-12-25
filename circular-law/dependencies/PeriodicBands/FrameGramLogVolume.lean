module

public import PeriodicBands.FreshMiddlePolarFactors

/-! # Logarithmic Gram volume and exact right-factor cancellation -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

def frameGramLogVolume {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (N : Matrix ι κ ℂ) : ℝ := Real.log (N.conjTranspose * N).det.re / 2

theorem frame_gram_right_factor_det {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (N : Matrix ι κ ℂ) (E : Matrix κ κ ℂ) :
    ((N * E).conjTranspose * (N * E)).det =
      ((‖E.det‖ ^ 2 : ℝ) : ℂ) * (N.conjTranspose * N).det := by
  have hGram : (N * E).conjTranspose * (N * E) = E.conjTranspose * (N.conjTranspose * N) * E := by
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [hGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hNorm : star E.det * E.det = ((‖E.det‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [← hNorm]
  ring

theorem frame_gram_right_factor_log {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (N : Matrix ι κ ℂ) (E : Matrix κ κ ℂ)
    (hN : (N.conjTranspose * N).PosDef) (hE : IsUnit E) :
    frameGramLogVolume (N * E) = frameGramLogVolume N + Real.log ‖E.det‖ := by
  have hNorm : 0 < ‖E.det‖ := norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hE).ne_zero
  have hGram : 0 < (N.conjTranspose * N).det.re := (RCLike.pos_iff.mp hN.det_pos).1
  have hReal : ((N * E).conjTranspose * (N * E)).det.re = ‖E.det‖ ^ 2 * (N.conjTranspose * N).det.re := by
    rw [frame_gram_right_factor_det]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold frameGramLogVolume
  rw [hReal, Real.log_mul (sq_pos_of_pos hNorm).ne' hGram.ne', Real.log_pow]
  ring

theorem frame_gram_posDef_of_left_inverse {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (N : Matrix ι κ ℂ) (K : Matrix κ ι ℂ) (hK : K * N = 1) :
    (N.conjTranspose * N).PosDef := by
  have hRight : N.conjTranspose * K.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, hK, Matrix.conjTranspose_one]
  simpa only [Matrix.conjTranspose_conjTranspose] using!
    right_inverse_row_gram_posDef N.conjTranspose K.conjTranspose hRight

theorem middle_polar_numerator_gram_posDef {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ) (R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hC : IsUnit C) (hS : (S.conjTranspose * S).PosDef) :
    ((middlePolarNumerator B C Z z R S).conjTranspose * middlePolarNumerator B C Z z R S).PosDef := by
  let L := framePolarIsometry (B⁻¹.conjTranspose * S)
  have hH := transformed_frame_gram_posDef B S hB hS
  have hLIso : L.conjTranspose * L = 1 := framePolarIsometry_isometry _ hH
  let K : Matrix (Fin r) (Fin w ⊕ Fin w) ℂ := Matrix.fromCols (-(L.conjTranspose * C⁻¹.conjTranspose)) 0
  have hCInv : C⁻¹.conjTranspose * C.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hC),
      Matrix.conjTranspose_one]
  have hK : K * middlePolarNumerator B C Z z R S = 1 := by
    simp only [K, middlePolarNumerator, Matrix.fromCols_mul_fromRows, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg, Matrix.zero_mul, add_zero]
    change (L.conjTranspose * C⁻¹.conjTranspose) * (C.conjTranspose * L) = 1
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc C⁻¹.conjTranspose, hCInv, Matrix.one_mul, hLIso]
  exact frame_gram_posDef_of_left_inverse _ K hK

def freshMiddleLogRatio {w r : ℕ} (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ) : ℝ :=
  frameGramLogVolume ((freshMiddleTransfer B C Z z).conjTranspose * Matrix.fromRows R S) -
    Real.log ‖((Matrix.fromRows R S).conjTranspose * freshMiddleTransfer B C Z z * Matrix.fromRows P Q).det‖

theorem fresh_middle_log_ratio_polar_cancellation {w r : ℕ}
    (B C Z : Matrix (Fin w) (Fin w) ℂ) (z : ℂ)
    (P Q R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hC : IsUnit C)
    (hQ : (Q.conjTranspose * Q).PosDef) (hS : (S.conjTranspose * S).PosDef)
    (hM : (actualMiddlePolarCompression B C Z z P Q R S).det ≠ 0) :
    freshMiddleLogRatio B C Z z P Q R S =
      frameGramLogVolume (middlePolarNumerator B C Z z R S) -
        Real.log ‖(actualMiddlePolarCompression B C Z z P Q R S).det‖ + lowerFrameHeight Q := by
  have hH := transformed_frame_gram_posDef B S hB hS
  have hEL := (framePolarFactor_posDef _ hH).isUnit
  have hELNorm : 0 < ‖(framePolarFactor (B⁻¹.conjTranspose * S)).det‖ :=
    norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp hEL).ne_zero
  have hEQNorm : 0 < ‖(framePolarFactor Q).det‖ :=
    norm_pos_iff.mpr ((Matrix.isUnit_iff_isUnit_det _).mp (framePolarFactor_posDef Q hQ).isUnit).ne_zero
  have hMNorm : 0 < ‖(actualMiddlePolarCompression B C Z z P Q R S).det‖ := norm_pos_iff.mpr hM
  unfold freshMiddleLogRatio
  rw [fresh_middle_actual_adjoint_factor B C Z z R S hB hS,
    frame_gram_right_factor_log _ _ (middle_polar_numerator_gram_posDef B C Z z R S hB hC hS) hEL,
    fresh_middle_actual_overlap_determinant B C Z z P Q R S hB hQ hS,
    Real.log_mul (mul_pos hELNorm hMNorm).ne' hEQNorm.ne',
    Real.log_mul hELNorm.ne' hMNorm.ne', frame_polar_factor_log_det Q hQ]
  ring

end PeriodicBands
