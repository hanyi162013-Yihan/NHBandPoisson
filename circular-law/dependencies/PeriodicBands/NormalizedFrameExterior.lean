module

public import PeriodicBands.ClearedExteriorFrameLoss

/-! # The actual normalized decomposable probe and its determinant-overlap logarithm -/

@[expose] public section
noncomputable section
open Matrix BernoulliLinearAlgebra MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

def normalizedFrameExterior {d r : ℕ} (Y : Matrix (Fin d) (Fin r) ℂ) :
    EuclideanSpace ℂ (Set.powersetCard (Fin d) r) :=
  ((‖frameExteriorVector Y‖⁻¹ : ℝ) : ℂ) • frameExteriorVector Y

theorem frameExteriorVector_continuous (d r : ℕ) :
    Continuous (frameExteriorVector (ι := Fin d) (r := r)) := by
  change Continuous (fun Y : Matrix (Fin d) (Fin r) ℂ => WithLp.toLp 2
    (fun I => minor r Y I (fullFiniteRowSet r)))
  unfold minor
  fun_prop

theorem normalizedFrameExterior_measurable (d r : ℕ) :
    Measurable (normalizedFrameExterior (d := d) (r := r)) := by
  have hF := (frameExteriorVector_continuous d r).measurable
  change Measurable (fun Y : Matrix (Fin d) (Fin r) ℂ => WithLp.toLp 2
    (fun I => ((‖frameExteriorVector Y‖⁻¹ : ℝ) : ℂ) * frameExteriorVector Y I))
  unfold frameExteriorVector minor
  fun_prop

theorem normalized_frame_exterior_unit {d r : ℕ} (Y : Matrix (Fin d) (Fin r) ℂ)
    (hY : frameExteriorVector Y ≠ 0) : ‖normalizedFrameExterior Y‖ = 1 := by
  rw [normalizedFrameExterior, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hY)]

theorem frame_exterior_nonzero_of_gram_posDef {d r : ℕ} (Y : Matrix (Fin d) (Fin r) ℂ)
    (hY : (Y.conjTranspose * Y).PosDef) : frameExteriorVector Y ≠ 0 := by
  have hPositive : 0 < (Y.conjTranspose * Y).det.re := (RCLike.pos_iff.mp hY.det_pos).1
  have h := frame_exterior_norm_square Y
  intro hZero
  rw [hZero, norm_zero, zero_pow (by omega)] at h
  linarith

theorem normalized_frame_exterior_inner_det {d r : ℕ} (Y V : Matrix (Fin d) (Fin r) ℂ) :
    inner ℂ (normalizedFrameExterior Y) (frameExteriorVector V) =
      ((‖frameExteriorVector Y‖⁻¹ : ℝ) : ℂ) * (Y.conjTranspose * V).det := by
  rw [normalizedFrameExterior, inner_smul_left, frame_exterior_inner_det]
  simp

theorem normalized_frame_exterior_overlap_loss {d r : ℕ} (Y V : Matrix (Fin d) (Fin r) ℂ)
    (hY : (Y.conjTranspose * Y).PosDef) (hOverlap : (Y.conjTranspose * V).det ≠ 0) :
    -Real.log (‖inner ℂ (normalizedFrameExterior Y) (frameExteriorVector V)‖ ^ 2) =
      2 * (frameGramLogVolume Y - Real.log ‖(Y.conjTranspose * V).det‖) := by
  have hNorm : ‖frameExteriorVector Y‖ ≠ 0 := norm_ne_zero_iff.mpr (frame_exterior_nonzero_of_gram_posDef Y hY)
  rw [normalized_frame_exterior_inner_det, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), Real.log_pow,
    Real.log_mul (inv_ne_zero hNorm) (norm_ne_zero_iff.mpr hOverlap), Real.log_inv,
    frame_exterior_log_norm Y hY]
  ring

theorem frame_exterior_norm_unitary_left {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.conjTranspose * A = 1) (Y : Matrix (Fin d) (Fin r) ℂ) :
    ‖frameExteriorVector (A * Y)‖ = ‖frameExteriorVector Y‖ := by
  have hGram : (A * Y).conjTranspose * (A * Y) = Y.conjTranspose * Y := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Y.conjTranspose * (A.conjTranspose * A) * Y := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hA, Matrix.mul_one]
  have h := frame_exterior_norm_square (A * Y)
  rw [hGram, ← frame_exterior_norm_square Y] at h
  nlinarith [norm_nonneg (frameExteriorVector (A * Y)), norm_nonneg (frameExteriorVector Y)]

theorem normalized_frame_exterior_unitary_action {d r : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.conjTranspose * A = 1) (Y : Matrix (Fin d) (Fin r) ℂ) :
    normalizedFrameExterior (A * Y) = (compound r A).toEuclideanLin (normalizedFrameExterior Y) := by
  unfold normalizedFrameExterior
  rw [map_smul, compound_frame_exterior_vector, frame_exterior_norm_unitary_left A hA Y]

end PeriodicBands
