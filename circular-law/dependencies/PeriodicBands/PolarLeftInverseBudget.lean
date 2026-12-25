module

public import PeriodicBands.PolarFrameGeometry
public import PeriodicBands.KernelWhiteningGram

/-! # D.22: the inverse left polar factor costs only height and panel volume -/

@[expose] public section
noncomputable section
open Matrix
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

def framePolarLeftInverse {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℂ) : Matrix (Fin r) (Fin n) ℂ :=
  (framePolarFactor S)⁻¹ * (framePolarIsometry S).conjTranspose

theorem frame_polar_left_inverse {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℂ)
    (hS : (S.conjTranspose * S).PosDef) : framePolarLeftInverse S * S = 1 := by
  conv_lhs => arg 2; rw [← frame_polar_decomposition S hS]
  change ((framePolarFactor S)⁻¹ * (framePolarIsometry S).conjTranspose) *
    (framePolarIsometry S * framePolarFactor S) = 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (framePolarIsometry S).conjTranspose,
    framePolarIsometry_isometry S hS, Matrix.one_mul]
  exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (framePolarFactor_posDef S hS).isUnit)

theorem frame_polar_left_inverse_graph_volume {n r : ℕ} (S : Matrix (Fin n) (Fin r) ℂ)
    (hS : (S.conjTranspose * S).PosDef) :
    rectangularGraphLogVolume (framePolarLeftInverse S) = graphLogVolume (framePolarFactor S)⁻¹ := by
  have hStar : ((framePolarFactor S)⁻¹).conjTranspose = (framePolarFactor S)⁻¹ :=
    (framePolarFactor_posDef S hS).inv.isHermitian
  have hGram : framePolarLeftInverse S * (framePolarLeftInverse S).conjTranspose =
      (framePolarFactor S)⁻¹ * (framePolarFactor S)⁻¹ := by
    simp only [framePolarLeftInverse, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hStar,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (framePolarIsometry S).conjTranspose,
      framePolarIsometry_isometry S hS, Matrix.one_mul]
  rw [rectangularGraphLogVolume, graphLogVolume_eq_half_log_gramEnergy]
  unfold BernoulliLinearAlgebra.gramEnergy
  rw [hGram, hStar]

theorem split_frame_lower_energy_le {m n r : ℕ}
    (R : Matrix (Fin m) (Fin r) ℂ) (S : Matrix (Fin n) (Fin r) ℂ)
    (hFrame : R.conjTranspose * R + S.conjTranspose * S = 1) :
    (∑ i, ∑ j, ‖S i j‖ ^ 2) ≤ (r : ℝ) := by
  have hTrace := congrArg (fun A : Matrix (Fin r) (Fin r) ℂ => A.trace.re) hFrame
  simp only [Matrix.trace_add, Complex.add_re, rectangular_gram_trace_energy,
    Matrix.trace_one, Fintype.card_fin, Complex.natCast_re] at hTrace
  have hR : 0 ≤ ∑ i, ∑ j, ‖R i j‖ ^ 2 := by positivity
  linarith

theorem split_frame_polar_inverse_graph_budget {m n r : ℕ}
    (R : Matrix (Fin m) (Fin r) ℂ) (S : Matrix (Fin n) (Fin r) ℂ)
    (hFrame : R.conjTranspose * R + S.conjTranspose * S = 1)
    (hS : (S.conjTranspose * S).PosDef) :
    graphLogVolume (framePolarFactor S)⁻¹ ≤ lowerFrameHeight S + (r : ℝ) / 2 := by
  rw [inverse_frame_polar_graph_identity S hS]
  have hGraph := rectangular_graph_volume_energy_le S
  have hEnergy := split_frame_lower_energy_le R S hFrame
  linarith

theorem transformed_frame_polar_left_inverse {w r : ℕ}
    (B : Matrix (Fin w) (Fin w) ℂ) (S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hS : (S.conjTranspose * S).PosDef) :
    (framePolarLeftInverse S * B.conjTranspose) * (B⁻¹.conjTranspose * S) = 1 := by
  have hCancel : B.conjTranspose * B⁻¹.conjTranspose = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB),
      Matrix.conjTranspose_one]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc B.conjTranspose, hCancel, Matrix.one_mul]
  exact frame_polar_left_inverse S hS

theorem transformed_frame_gram_posDef {w r : ℕ}
    (B : Matrix (Fin w) (Fin w) ℂ) (S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hS : (S.conjTranspose * S).PosDef) :
    ((B⁻¹.conjTranspose * S).conjTranspose * (B⁻¹.conjTranspose * S)).PosDef :=
  left_inverse_column_gram_posDef _ _ (transformed_frame_polar_left_inverse B S hB hS)

theorem inverse_left_polar_factor_budget_D22 {w r : ℕ}
    (B : Matrix (Fin w) (Fin w) ℂ) (R S : Matrix (Fin w) (Fin r) ℂ)
    (hB : IsUnit B) (hFrame : R.conjTranspose * R + S.conjTranspose * S = 1)
    (hS : (S.conjTranspose * S).PosDef) :
    graphLogVolume (framePolarFactor (B⁻¹.conjTranspose * S))⁻¹ ≤
      lowerFrameHeight S + graphLogVolume B + (r : ℝ) / 2 := by
  have hK := transformed_frame_polar_left_inverse B S hB hS
  have hMin := inverse_polar_factor_le_left_inverse_graph _ _ hK
  have hIso := framePolarIsometry_isometry S hS
  obtain ⟨I, hI, _⟩ := coisometry_has_nonsingular_column_minor (framePolarIsometry S).conjTranspose
    (by simpa only [Matrix.conjTranspose_conjTranspose] using! hIso)
  have hrw : r ≤ w := by simpa only [Fintype.card_fin] using! Fintype.card_le_of_injective I hI
  have hProduct := rectangular_graph_volume_square_left_mul hrw B (framePolarLeftInverse S).conjTranspose
  have hCost : rectangularGraphLogVolume (framePolarLeftInverse S * B.conjTranspose) ≤
      graphLogVolume B + graphLogVolume (framePolarFactor S)⁻¹ := by
    rw [← rectangularGraphLogVolume_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    simpa only [rectangularGraphLogVolume_conjTranspose, frame_polar_left_inverse_graph_volume S hS] using! hProduct
  have hHeight := split_frame_polar_inverse_graph_budget R S hFrame hS
  linarith

end PeriodicBands
