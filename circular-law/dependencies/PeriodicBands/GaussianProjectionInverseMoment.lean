module

public import PeriodicBands.GaussianCoisometryLaw
public import PeriodicBands.ComplexGaussianInverseNorm
public import EllipticLaw.Appendix.IndependentCoordinateMaps

/-! # The actual complex Gaussian projection has an inverse-norm budget in its true rank -/

@[expose] public section
noncomputable section
open MeasureTheory Module
namespace PeriodicBands
open EllipticLaw
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 1800000

def complexSubspaceCoordinateIsometry {d : ℕ} (V : Submodule ℂ (EuclideanSpace ℂ (Fin d))) :
    EuclideanSpace ℂ (Fin (finrank ℂ V)) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d) :=
  V.subtypeₗᵢ.comp (stdOrthonormalBasis ℂ V).repr.symm.toLinearIsometry

theorem complex_subspace_coordinate_adjoint {d : ℕ}
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (x : EuclideanSpace ℂ (Fin d)) :
    (complexSubspaceCoordinateIsometry V).toContinuousLinearMap.adjoint x =
      (stdOrthonormalBasis ℂ V).repr (V.orthogonalProjectionOnto x) := by
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  change inner ℂ x (((stdOrthonormalBasis ℂ V).repr.symm y : V) : EuclideanSpace ℂ (Fin d)) =
    inner ℂ ((stdOrthonormalBasis ℂ V).repr (V.orthogonalProjectionOnto x)) y
  exact (((stdOrthonormalBasis ℂ V).repr.inner_map_eq_flip (V.orthogonalProjectionOnto x) y).trans
    (V.inner_orthogonalProjectionOnto_eq_of_mem_right ((stdOrthonormalBasis ℂ V).repr.symm y) x)).symm

theorem complex_subspace_coordinate_adjoint_norm {d : ℕ}
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (x : EuclideanSpace ℂ (Fin d)) :
    ‖(complexSubspaceCoordinateIsometry V).toContinuousLinearMap.adjoint x‖ = ‖V.starProjection x‖ := by
  rw [complex_subspace_coordinate_adjoint, (stdOrthonormalBasis ℂ V).repr.norm_map]
  rfl

theorem standard_complex_gaussian_projection_inverse_moment {d : ℕ}
    (V : Submodule ℂ (EuclideanSpace ℂ (Fin d))) (hV : 0 < finrank ℂ V) :
    Integrable (fun x => ‖V.starProjection x‖⁻¹) (standardComplexGaussian d) ∧
      (∫ x, ‖V.starProjection x‖⁻¹ ∂standardComplexGaussian d) ≤
        (1 + Real.exp 1) / Real.sqrt (finrank ℂ V : ℝ) := by
  let J := complexSubspaceCoordinateIsometry V
  have hMP := standard_complex_gaussian_coisometry_measurePreserving J
  have hInverse := standard_complex_gaussian_inverse_norm_mean hV
  have hInt := hMP.integrable_comp_of_integrable hInverse.1
  have hIntegral := integral_comp_measurePreserving hMP hInverse.1.aestronglyMeasurable
  have hNorm := complex_subspace_coordinate_adjoint_norm V
  refine ⟨?_, ?_⟩
  · simpa only [J, Function.comp_def, complex_subspace_coordinate_adjoint_norm] using hInt
  · have hBound := hIntegral.trans_le hInverse.2
    simpa only [J, complex_subspace_coordinate_adjoint_norm] using hBound

end PeriodicBands
