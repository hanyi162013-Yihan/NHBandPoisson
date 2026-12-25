module

public import PeriodicBands.PolarLeftInverseBudget
public import PeriodicBands.PositiveLogDetTrace

/-! # Inverse column-Gram trace controls the actual polar left-inverse graph cost -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

theorem inverse_frame_polar_graph_gram {w r : ℕ} (B : Matrix (Fin w) (Fin r) ℂ)
    (hB : (B.conjTranspose * B).PosDef) :
    graphLogVolume (framePolarFactor B)⁻¹ = Real.log (1 + (B.conjTranspose * B)⁻¹).det.re / 2 := by
  have hStar : ((framePolarFactor B)⁻¹).conjTranspose = (framePolarFactor B)⁻¹ :=
    (framePolarFactor_posDef B hB).inv.isHermitian
  have hSquare : (framePolarFactor B)⁻¹ * (framePolarFactor B)⁻¹ = (B.conjTranspose * B)⁻¹ := by
    rw [← framePolarFactor_square B hB, Matrix.mul_inv_rev]
  rw [graphLogVolume_eq_half_log_gramEnergy]
  unfold BernoulliLinearAlgebra.gramEnergy
  rw [hStar, hSquare]

theorem inverse_frame_polar_graph_trace_budget {w r : ℕ} (B : Matrix (Fin w) (Fin r) ℂ)
    (hB : (B.conjTranspose * B).PosDef) {T : ℝ} (hT : 0 ≤ T)
    (hTrace : ((B.conjTranspose * B)⁻¹).trace.re ≤ (r : ℝ) * T) :
    graphLogVolume (framePolarFactor B)⁻¹ ≤ (r : ℝ) / 2 * Real.log (1 + T) := by
  rw [inverse_frame_polar_graph_gram B hB]
  have h := positive_log_det_one_add_le_trace_average (B.conjTranspose * B)⁻¹ hB.inv.posSemidef hT
    (by simpa only [Fintype.card_fin] using! hTrace)
  simp only [Fintype.card_fin] at h
  nlinarith

theorem frame_polar_left_inverse_trace_budget {w r : ℕ} (B : Matrix (Fin w) (Fin r) ℂ)
    (hB : (B.conjTranspose * B).PosDef) {T : ℝ} (hT : 0 ≤ T)
    (hTrace : ((B.conjTranspose * B)⁻¹).trace.re ≤ (r : ℝ) * T) :
    rectangularGraphLogVolume (framePolarLeftInverse B) ≤ (r : ℝ) / 2 * Real.log (1 + T) := by
  rw [frame_polar_left_inverse_graph_volume B hB]
  exact inverse_frame_polar_graph_trace_budget B hB hT hTrace

end PeriodicBands
