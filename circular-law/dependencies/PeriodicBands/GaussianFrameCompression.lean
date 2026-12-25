module

public import PeriodicBands.GaussianCoisometryLaw
public import PeriodicBands.GaussianSquareDeterminantMoment
public import PeriodicBands.RectangularGraphSingularLog
public import PeriodicBands.EuclideanRowRestriction

/-! # Every fixed orthonormal frame compresses the actual Gaussian columns to a square Gaussian law -/

@[expose] public section
noncomputable section
open Matrix MeasureTheory
open scoped BigOperators Matrix.Norms.Elementwise
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

def orthonormalFrameIsometry {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℂ)
    (hV : V.conjTranspose * V = 1) : EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
  { V.toEuclideanLin with norm_map' := orthonormal_frame_euclidean_norm V hV }

theorem orthonormal_frame_isometry_adjoint {d r : ℕ} (V : Matrix (Fin d) (Fin r) ℂ)
    (hV : V.conjTranspose * V = 1) (x : EuclideanSpace ℂ (Fin d)) :
    (orthonormalFrameIsometry V hV).toContinuousLinearMap.adjoint x = V.conjTranspose.toEuclideanLin x := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ x (V.toEuclideanLin y) = inner ℂ (V.conjTranspose.toEuclideanLin x) y
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

theorem complex_gaussian_frame_compression_measurePreserving {d r : ℕ}
    (V : Matrix (Fin d) (Fin r) ℂ) (hV : V.conjTranspose * V = 1) :
    MeasurePreserving (fun Y : Matrix (Fin d) (Fin r) ℂ => V.conjTranspose * Y)
      (complexGaussianMatrixLaw d r) (complexGaussianMatrixLaw r r) := by
  let J := orthonormalFrameIsometry V hV
  have hColumns := measurePreserving_pi (fun _ : Fin r => standardComplexGaussian d)
    (fun _ : Fin r => standardComplexGaussian r)
    (fun _ => standard_complex_gaussian_coisometry_measurePreserving J)
  have h := (complex_frame_columns_measurePreserving r r).comp
    (hColumns.comp (MeasurePreserving.symm (complexFrameColumnEquiv d r) (complex_frame_columns_measurePreserving d r)))
  convert h using 1
  funext Y
  ext i j
  change (V.conjTranspose * Y) i j = J.toContinuousLinearMap.adjoint ((complexFrameColumnEquiv d r).symm Y j) i
  rw [orthonormal_frame_isometry_adjoint]
  rw [to_euclidean_lin_apply_entry]
  rfl

theorem complex_gaussian_overlap_minor_inverse_moment {d r : ℕ}
    (V : Matrix (Fin d) (Fin r) ℂ) (hV : V.conjTranspose * V = 1) :
    Integrable (fun Y : Matrix (Fin d) (Fin r) ℂ => ‖(V.conjTranspose * Y).det‖⁻¹) (complexGaussianMatrixLaw d r) ∧
      (∫ Y, ‖(V.conjTranspose * Y).det‖⁻¹ ∂complexGaussianMatrixLaw d r) ≤
        (1 + Real.exp 1) ^ r / Real.sqrt (r.factorial : ℝ) := by
  have hMP := complex_gaussian_frame_compression_measurePreserving V hV
  have h := complex_gaussian_square_inverse_determinant_moment r
  refine ⟨hMP.integrable_comp_of_integrable h.1, ?_⟩
  exact (EllipticLaw.integral_comp_measurePreserving hMP h.1.aestronglyMeasurable).trans_le h.2

end PeriodicBands
