module

public import NHBandPoisson.MultivariateGaussianCoordinateMoments

/-! A coordinate readout may repeat or omit coordinates of a finite
Gaussian vector. Its covariance is the corresponding submatrix. -/

@[expose] public section

noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix

namespace NHBandPoisson

variable {I J : Type*}

def euclideanCoordinateReadout (t : J → I) : EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ PiLp.proj 2 (fun _ : I ↦ ℝ) (t j))

theorem euclideanCoordinateReadout_apply (t : J → I) (x : EuclideanSpace ℝ I) (j : J) :
    euclideanCoordinateReadout t x j = x (t j) := rfl

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

set_option maxHeartbeats 1400000 in
theorem measurePreserving_euclideanCoordinateReadout_multivariateGaussian
    (t : J → I) (μ : EuclideanSpace ℝ I) {K : Matrix I I ℝ} (hK : K.PosSemidef) :
    MeasurePreserving (euclideanCoordinateReadout t) (multivariateGaussian μ K)
      (multivariateGaussian (euclideanCoordinateReadout t μ) (K.submatrix t t)) := by
  let T := euclideanCoordinateReadout t
  refine ⟨T.continuous.measurable, ?_⟩
  change (multivariateGaussian μ K).map T = multivariateGaussian (T μ) (K.submatrix t t)
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [T.integral_id_map, integral_id_multivariateGaussian]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · have h (i : J) : (fun x : EuclideanSpace ℝ J ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis i, x⟫) ∘ T =
        fun x ↦ x (t i) := by
      funext x
      simp [PiLp.inner_apply, T, euclideanCoordinateReadout_apply]
    rw [h, h, covariance_eval_multivariateGaussian hK,
      covarianceBilin_multivariateGaussian (hK.submatrix t)]
    simp
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact T.continuous.measurable.aemeasurable
  · exact IsGaussian.memLp_two_id

end NHBandPoisson
