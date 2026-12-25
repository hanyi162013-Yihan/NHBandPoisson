module

public import NHBandPoisson.MultivariateGaussianCoordinateLimit
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! Linear matrix readouts of a Gaussian have the expected cross
covariance. Vanishing cross covariance gives independent readouts. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory

namespace NHBandPoisson

variable {I J K : Type*} [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
open scoped Matrix

def gaussianMatrixReadout (A : Matrix J I ℝ) :
    EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J :=
  (Matrix.toEuclideanLin (𝕜:=ℝ) A).toContinuousLinearMap

theorem gaussianMatrixReadout_eval (A : Matrix J I ℝ) (x : EuclideanSpace ℝ I) (i : J) :
    gaussianMatrixReadout A x i=(A *ᵥ x.ofLp) i := rfl

theorem covariance_gaussianMatrixReadout (m : EuclideanSpace ℝ I) {S : Matrix I I ℝ}
    (hS : S.PosSemidef) (A : Matrix J I ℝ) (B : Matrix K I ℝ) (i : J) (j : K) :
    cov[fun x ↦ gaussianMatrixReadout A x i, fun x ↦ gaussianMatrixReadout B x j;
      multivariateGaussian m S]=(A*S*Bᵀ) i j := by
  let V := EuclideanSpace ℝ I
  have hA : (fun x : V ↦ gaussianMatrixReadout A x i)=
      (fun x : V ↦ ⟪WithLp.toLp 2 (A i),x⟫_ℝ) := by
    funext x
    simp [gaussianMatrixReadout_eval,Matrix.mulVec,dotProduct,PiLp.inner_apply,mul_comm]
  have hB : (fun x : V ↦ gaussianMatrixReadout B x j)=
      (fun x : V ↦ ⟪WithLp.toLp 2 (B j),x⟫_ℝ) := by
    funext x
    simp [gaussianMatrixReadout_eval,Matrix.mulVec,dotProduct,PiLp.inner_apply,mul_comm]
  rw [hA,hB,← covarianceBilin_apply_eq_cov,covarianceBilin_multivariateGaussian hS,
    Matrix.mul_assoc]
  · rfl
  · exact IsGaussian.memLp_two_id

theorem indepFun_gaussianMatrixReadout_of_cross_zero (m : EuclideanSpace ℝ I)
    {S : Matrix I I ℝ} (hS : S.PosSemidef) (A : Matrix J I ℝ) (B : Matrix K I ℝ)
    (h : A*S*Bᵀ=0) :
    IndepFun (fun x : EuclideanSpace ℝ I ↦ (gaussianMatrixReadout A x).ofLp)
      (fun x : EuclideanSpace ℝ I ↦ (gaussianMatrixReadout B x).ofLp)
      (multivariateGaussian m S) := by
  let V := EuclideanSpace ℝ I
  let μ := multivariateGaussian m S
  let R : V →L[ℝ] ((J → ℝ) × (K → ℝ)) :=
    ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : J ↦ ℝ)).toContinuousLinearMap.comp
      (gaussianMatrixReadout A)).prod
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : K ↦ ℝ)).toContinuousLinearMap.comp
        (gaussianMatrixReadout B))
  have hG : HasGaussianLaw (fun x : V ↦
      ((gaussianMatrixReadout A x).ofLp,(gaussianMatrixReadout B x).ofLp)) μ :=
    IsGaussian.hasGaussianLaw_id.map_of_measurable R R.continuous.measurable
  apply hG.indepFun_of_covariance_eval
  intro i j
  rw [covariance_gaussianMatrixReadout m hS A B i j,h,Matrix.zero_apply]

omit [Fintype K] in
theorem multivariateGaussian_map_gaussianMatrixReadout [DecidableEq J]
    (m : EuclideanSpace ℝ I) {S : Matrix I I ℝ} (hS : S.PosSemidef) (A : Matrix J I ℝ) :
    (multivariateGaussian m S).map (gaussianMatrixReadout A) =
      multivariateGaussian (gaussianMatrixReadout A m) (A*S*Aᵀ) := by
  let T := gaussianMatrixReadout A
  have hP : (A*S*Aᵀ).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS.mul_mul_conjTranspose_same _
  change (multivariateGaussian m S).map T=multivariateGaussian (T m) (A*S*Aᵀ)
  apply IsGaussian.ext
  · simp only [id_eq,integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map,integral_id_multivariateGaussian]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov,covariance_map]
  · have h (b : J) : (fun u ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis b,u⟫_ℝ) ∘ T =
        fun u ↦ gaussianMatrixReadout A u b := by
      ext x
      simp [T,PiLp.inner_apply]
    simp_rw [h,covariance_gaussianMatrixReadout m hS A A,
      covarianceBilin_multivariateGaussian hP]
    simp
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

end NHBandPoisson
