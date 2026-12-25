module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! A rectangular real matrix applied to a standard Euclidean Gaussian
has the multivariate Gaussian law with the corresponding Gram covariance. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix RealInnerProductSpace

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def rectangularEuclideanLinear (A : Matrix I J ℝ) :
    EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I :=
  A.toEuclideanLin.toContinuousLinearMap

theorem rectangularEuclideanLinear_apply (A : Matrix I J ℝ) (x : EuclideanSpace ℝ J) (i : I) :
    rectangularEuclideanLinear A x i = (A *ᵥ (x : J → ℝ)) i := rfl

theorem rectangularEuclideanLinear_adjoint (A : Matrix I J ℝ) :
    (rectangularEuclideanLinear A).adjoint = rectangularEuclideanLinear Aᴴ := by
  ext x i
  change A.toEuclideanLin.adjoint x i = Aᴴ.toEuclideanLin x i
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]

set_option maxHeartbeats 1600000 in
theorem map_stdGaussian_rectangularEuclideanLinear (A : Matrix I J ℝ) :
    (stdGaussian (EuclideanSpace ℝ J)).map (rectangularEuclideanLinear A) =
      multivariateGaussian (0 : EuclideanSpace ℝ I) (A * Aᴴ) := by
  let V := EuclideanSpace ℝ J
  let U := EuclideanSpace ℝ I
  let ν := stdGaussian V
  let L := rectangularEuclideanLinear A
  let μ := ν.map L
  have : IsGaussian μ :=
    (IsGaussian.hasGaussianLaw_id (μ := ν).map_of_measurable L L.continuous.measurable).isGaussian_map
  change μ = multivariateGaussian (0 : U) (A * Aᴴ)
  apply IsGaussian.ext
  · change (∫ x, x ∂μ) = ∫ x, x ∂multivariateGaussian (0 : U) (A * Aᴴ)
    rw [show ∫ x, x ∂μ = L (∫ x, x ∂ν) from L.integral_id_map IsGaussian.integrable_id,
      show ∫ x, x ∂ν = 0 from integral_id_stdGaussian, map_zero, integral_id_multivariateGaussian]
  · ext u v
    rw [show covarianceBilin μ u v = covarianceBilin ν (L.adjoint u) (L.adjoint v) from
      covarianceBilin_map IsGaussian.memLp_two_id L u v]
    change covarianceBilin (stdGaussian V) (L.adjoint u) (L.adjoint v) = _
    rw [covarianceBilin_stdGaussian, innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_left,
      covarianceBilin_multivariateGaussian (Matrix.posSemidef_self_mul_conjTranspose A)]
    change ⟪u, rectangularEuclideanLinear A ((rectangularEuclideanLinear A).adjoint v)⟫ = _
    rw [rectangularEuclideanLinear_adjoint, PiLp.inner_apply]
    simp only [RCLike.inner_apply', RCLike.conj_to_real, rectangularEuclideanLinear_apply]
    change (u : I → ℝ) ⬝ᵥ (A *ᵥ (Aᴴ *ᵥ (v : I → ℝ))) = _
    rw [Matrix.mulVec_mulVec]

end NHBandPoisson
