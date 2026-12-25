module

public import NHBandPoisson.CriticalRingEigenlineLogEdgeVector

/-! Coordinatewise scaling of a finite centered Gaussian multiplies
each covariance entry by both coordinate factors. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory InnerProductSpace

namespace NHBandPoisson

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "E" => EuclideanSpace ℝ ι

def gaussianDiagonalCovariance (a : ι → ℝ) (S : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ a i*S i j*a j

theorem gaussianDiagonalCovariance_posSemidef (a : ι → ℝ) {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) : (gaussianDiagonalCovariance a S).PosSemidef := by
  have h := hS.conjTranspose_mul_mul_same (Matrix.diagonal a)
  have hD : (Matrix.diagonal a)ᴴ = Matrix.diagonal a := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · simp [Matrix.conjTranspose_apply,hij,Ne.symm hij]
  have hEq : (Matrix.diagonal a)ᴴ*S*Matrix.diagonal a = gaussianDiagonalCovariance a S := by
    rw [hD]
    ext i j
    simp [gaussianDiagonalCovariance,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rwa [hEq] at h

def gaussianDiagonalMap (a : ι → ℝ) : E →L[ℝ] E :=
  Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.diagonal a)

theorem gaussianDiagonalMap_apply (a : ι → ℝ) (x : E) (i : ι) :
    gaussianDiagonalMap a x i = a i*x i := by
  simp [gaussianDiagonalMap,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec_diagonal]

set_option maxHeartbeats 9000000 in
theorem map_centeredMultivariateGaussianProbability_diagonal
    (a : ι → ℝ) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    (centeredMultivariateGaussianProbability S).map (gaussianDiagonalMap a) =
      centeredMultivariateGaussianProbability (gaussianDiagonalCovariance a S) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := multivariateGaussian (0:E) S
  let Q := gaussianDiagonalCovariance a S
  let F := gaussianDiagonalMap a
  change μ.map F = multivariateGaussian (0:E) Q
  have hQ := gaussianDiagonalCovariance_posSemidef a hS
  apply IsGaussian.ext
  · simp only [id_eq,integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map,integral_id_multivariateGaussian,map_zero]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun ι ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov,covariance_map]
  · have hInner (k : ι) : (fun u : E ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis k,u⟫_ℝ) =
        fun u ↦ u k := by ext; simp [PiLp.inner_apply]
    have hEval (k : ι) :
        (fun u ↦ ⟪(EuclideanSpace.basisFun ι ℝ).toBasis k,u⟫_ℝ) ∘ F =
          fun u ↦ a k*u k := by
        rw [hInner]
        funext u
        exact gaussianDiagonalMap_apply a u k
    rw [hEval i,hEval j,covariance_const_mul_left,covariance_const_mul_right]
    change a i*(a j*cov[fun x ↦ x i, fun x ↦ x j; multivariateGaussian (0:E) S]) = _
    rw [covariance_eval_multivariateGaussian hS,covarianceBilin_multivariateGaussian hQ]
    simp [gaussianDiagonalCovariance,mul_left_comm,mul_comm]
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · exact F.continuous.measurable.aemeasurable
  · exact IsGaussian.memLp_two_id (μ := μ.map F)

end NHBandPoisson
