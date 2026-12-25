module

public import NHBandPoisson.MultivariateGaussianCoordinateMoments
public import Mathlib.LinearAlgebra.SesquilinearForm.Star

/-! Means and covariances in Euclidean coordinates identify a Gaussian law
and give the positive semidefiniteness of its covariance matrix. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory RealInnerProductSpace Matrix

namespace NHBandPoisson

set_option maxHeartbeats 4800000 in
theorem gaussianLaw_eq_multivariateGaussian_of_coordinates {I : Type*} [Fintype I] [DecidableEq I]
    (μ : Measure (EuclideanSpace ℝ I)) [IsGaussian μ] (K : Matrix I I ℝ)
    (hMean : ∀ i, (∫ x, x i ∂μ) = 0)
    (hK : ∀ i j, cov[fun x ↦ x i,fun x ↦ x j;μ] = K i j) :
    μ = multivariateGaussian 0 K := by
  let b := (EuclideanSpace.basisFun I ℝ).toBasis
  have hInner (i : I) (x : EuclideanSpace ℝ I) : ⟪b i,x⟫ = x i := by
    simp [b,PiLp.inner_apply]
  have hB (i j : I) : covarianceBilin μ (b i) (b j) = K i j := by
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id]
    simpa only [hInner] using hK i j
  have hMatrix : LinearMap.toMatrix₂ b b (covarianceBilin μ).toBilinForm = K := by
    ext i j
    rw [LinearMap.toMatrix₂_apply,ContinuousLinearMap.toBilinForm_apply]
    exact hB i j
  have hPSD : K.PosSemidef := by
    rw [← hMatrix]
    exact (LinearMap.isPosSemidef_iff_posSemidef_toMatrix b).mp
      (LinearMap.BilinForm.isPosSemidef_iff.mp isPosSemidef_covarianceBilin)
  apply IsGaussian.ext
  · simp only [id_eq,integral_id_multivariateGaussian]
    ext i
    let T : EuclideanSpace ℝ I →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I ↦ ℝ) i
    change T (∫ x, x ∂μ) = 0
    rw [← show (∫ x, T x ∂μ) = T (∫ x, x ∂μ) from T.integral_comp_comm IsGaussian.integrable_id]
    exact hMean i
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis b fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
    hB,covarianceBilin_multivariateGaussian hPSD]
  simp [b]

end NHBandPoisson
