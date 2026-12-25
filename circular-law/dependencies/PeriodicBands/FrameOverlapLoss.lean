module

public import PeriodicBands.NormalizedFrameExterior

/-! # The measurable nonnegative overlap loss of an actual normalized frame -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

def frameOverlapLoss {d r : ℕ} (V Y : Matrix (Fin d) (Fin r) ℂ) : ℝ :=
  -Real.log (‖inner ℂ (normalizedFrameExterior Y) (frameExteriorVector V)‖ ^ 2)

theorem frame_overlap_loss_measurable {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℂ) :
    Measurable (frameOverlapLoss V) := by
  unfold frameOverlapLoss
  have h := normalizedFrameExterior_measurable d r
  fun_prop

theorem frame_overlap_loss_nonneg {d r : ℕ} (V Y : Matrix (Fin d) (Fin r) ℂ)
    (hV : V.conjTranspose * V = 1) : 0 ≤ frameOverlapLoss V Y := by
  have hN : ‖normalizedFrameExterior Y‖ ≤ 1 := by
    by_cases h : frameExteriorVector Y = 0
    · simp [normalizedFrameExterior, h]
    · exact (normalized_frame_exterior_unit Y h).le
  have hBound := norm_inner_le_norm (𝕜 := ℂ) (normalizedFrameExterior Y) (frameExteriorVector V)
  rw [frame_exterior_isometry_unit V hV, mul_one] at hBound
  have hSq : ‖inner ℂ (normalizedFrameExterior Y) (frameExteriorVector V)‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg (inner ℂ (normalizedFrameExterior Y) (frameExteriorVector V))]
  exact neg_nonneg.mpr (Real.log_nonpos (sq_nonneg _) hSq)

theorem frame_overlap_minor_adjoint {d r : ℕ} (V Y : Matrix (Fin d) (Fin r) ℂ) :
    (Y.conjTranspose * V).det = star ((V.conjTranspose * Y).det) := by
  rw [← Matrix.det_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem frame_overlap_minor_norm {d r : ℕ} (V Y : Matrix (Fin d) (Fin r) ℂ) :
    ‖(Y.conjTranspose * V).det‖ = ‖(V.conjTranspose * Y).det‖ := by
  rw [frame_overlap_minor_adjoint, norm_star]

end PeriodicBands
