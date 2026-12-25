module

public import PeriodicBands.IndependentVectorsNullSubspaces
public import PeriodicBands.FrameExteriorPolarNormalization
public import PeriodicBands.GaussianExteriorProbeLaw
public import PeriodicBands.ForwardRefreshMeasurability
public import PeriodicBands.ScalarMiddleOutsideHistory

/-! # The actual Gaussian exterior probe is almost surely unit and decomposable -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

theorem complex_frame_column_gram {d r : ℕ} (x : Fin r → EuclideanSpace ℂ (Fin d)) :
    (complexFrameColumnEquiv d r x).conjTranspose * complexFrameColumnEquiv d r x = Matrix.gram ℂ x := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.gram, PiLp.inner_apply, RCLike.inner_apply]
  apply Finset.sum_congr rfl
  intro k hk
  change star (x i k) * x j k = x j k * star (x i k)
  exact mul_comm _ _

theorem complex_gaussian_matrix_gram_posDef_ae {d r : ℕ} (hr : r ≤ d) :
    ∀ᵐ Y ∂complexGaussianMatrixLaw d r, (Y.conjTranspose * Y).PosDef := by
  have hE := complex_frame_columns_measurePreserving d r
  have hSet := column_gram_posDef_measurableSet
    (id : Matrix (Fin d) (Fin r) ℂ → Matrix (Fin d) (Fin r) ℂ) measurable_id
  apply measurePreserving_ae_target_of_ae_comp hE _ hSet
  filter_upwards [standard_complex_gaussian_columns_independent_ae hr] with x hx
  change ((complexFrameColumnEquiv d r x).conjTranspose * complexFrameColumnEquiv d r x).PosDef
  rw [complex_frame_column_gram]
  exact Matrix.posDef_gram_of_linearIndependent hx

theorem complex_gaussian_normalized_exterior_unit_ae {d r : ℕ} (hr : r ≤ d) :
    ∀ᵐ Y ∂complexGaussianMatrixLaw d r, ‖normalizedFrameExterior Y‖ = 1 := by
  filter_upwards [complex_gaussian_matrix_gram_posDef_ae hr] with Y hY
  exact normalized_frame_exterior_unit Y (frame_exterior_nonzero_of_gram_posDef Y hY)

theorem gaussian_exterior_probe_unit_ae {d r : ℕ} (hr : r ≤ d) :
    ∀ᵐ u ∂gaussianExteriorProbeLaw d r, ‖u‖ = 1 := by
  apply measurePreserving_ae_target_of_ae_comp (gaussian_exterior_probe_measurePreserving d r)
    (fun u => ‖u‖ = 1) (measurableSet_eq_fun measurable_norm measurable_const)
  exact complex_gaussian_normalized_exterior_unit_ae hr

theorem complex_gaussian_normalized_exterior_orthonormal_ae {d r : ℕ} (hr : r ≤ d) :
    ∀ᵐ Y ∂complexGaussianMatrixLaw d r,
      ∃ Q : Matrix (Fin d) (Fin r) ℂ, Q.conjTranspose * Q = 1 ∧ normalizedFrameExterior Y = frameExteriorVector Q := by
  filter_upwards [complex_gaussian_matrix_gram_posDef_ae hr] with Y hY
  exact normalized_frame_exterior_orthonormal_representation Y hY

end PeriodicBands
