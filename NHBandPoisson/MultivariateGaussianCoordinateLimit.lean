module

public import NHBandPoisson.WeightedSphericalPowerMomentLimit

/-! Finite Gaussian coordinate readouts and weak continuity in their
mean vector and covariance entries. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators InnerProductSpace Topology

namespace NHBandPoisson

def gaussianCoordinateMap {I J : Type*} [Fintype I] [Fintype J] (e : J → I) :
    EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J :=
  (show EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ J from
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ x (e j))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }).toContinuousLinearMap

theorem gaussianCoordinateMap_apply {I J : Type*} [Fintype I] [Fintype J] (e : J → I)
    (x : EuclideanSpace ℝ I) (j : J) : gaussianCoordinateMap e x j = x (e j) := rfl

theorem multivariateGaussian_map_gaussianCoordinateMap
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (μ : EuclideanSpace ℝ I) {A : Matrix I I ℝ} (hA : A.PosSemidef) (e : J → I) :
    (multivariateGaussian μ A).map (gaussianCoordinateMap e) =
      multivariateGaussian (gaussianCoordinateMap e μ) (A.submatrix e e) := by
  let T := gaussianCoordinateMap e
  change (multivariateGaussian μ A).map T = multivariateGaussian (T μ) (A.submatrix e e)
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map, integral_id_multivariateGaussian]
    exact IsGaussian.integrable_id
  rw [← ContinuousLinearMap.toBilinForm_inj]
  refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun J ℝ).toBasis fun i j ↦ ?_
  rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
    covarianceBilin_apply_eq_cov, covariance_map]
  · have h (k : J) : (fun u ↦ ⟪(EuclideanSpace.basisFun J ℝ).toBasis k, u⟫_ℝ) ∘ T =
        fun u ↦ u (e k) := by
      ext x
      simp [T, PiLp.inner_apply, gaussianCoordinateMap_apply]
    simp_rw [h, covariance_eval_multivariateGaussian hA,
      covarianceBilin_multivariateGaussian (hA.submatrix e)]
    simp
  any_goals exact Measurable.aestronglyMeasurable (by fun_prop)
  · fun_prop
  · exact IsGaussian.memLp_two_id

theorem multivariateGaussian_zero_map_add_right {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (u : EuclideanSpace ℝ I) :
    (multivariateGaussian (0 : EuclideanSpace ℝ I) A).map (fun x ↦ x + u) =
      multivariateGaussian u A := by
  unfold multivariateGaussian
  simp only [zero_add]
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [Function.comp_apply, add_comm]

def multivariateGaussianProbabilityLaw {I : Type*} [Fintype I] [DecidableEq I]
    (m : EuclideanSpace ℝ I) (A : Matrix I I ℝ) : ProbabilityMeasure (EuclideanSpace ℝ I) :=
  ⟨multivariateGaussian m A, inferInstance⟩

theorem tendsto_multivariateGaussianProbabilityLaw_of_entries {I : Type*} [Fintype I] [DecidableEq I]
    (m : ℕ → EuclideanSpace ℝ I) (m₀ : EuclideanSpace ℝ I) (hm : Tendsto m atTop (𝓝 m₀))
    (A : ℕ → Matrix I I ℝ) (A₀ : Matrix I I ℝ) (hA : ∀ n, (A n).PosSemidef) (hA₀ : A₀.PosSemidef)
    (h : ∀ i j, Tendsto (fun n ↦ A n i j) atTop (𝓝 (A₀ i j))) :
    Tendsto (fun n ↦ multivariateGaussianProbabilityLaw (m n) (A n)) atTop
      (𝓝 (multivariateGaussianProbabilityLaw m₀ A₀)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro u
  change Tendsto (fun n ↦ charFun (multivariateGaussian (m n) (A n)) u) atTop
    (𝓝 (charFun (multivariateGaussian m₀ A₀) u))
  simp_rw [charFun_multivariateGaussian (hA _), charFun_multivariateGaussian hA₀]
  have hMean : Tendsto (fun n ↦ ⟪u, m n⟫_ℝ) atTop (𝓝 ⟪u, m₀⟫_ℝ) :=
    ((continuous_const.inner continuous_id).tendsto m₀).comp hm
  have hQ : Tendsto (fun n ↦ u ⬝ᵥ (A n) *ᵥ u) atTop (𝓝 (u ⬝ᵥ A₀ *ᵥ u)) := by
    simp only [dotProduct, Matrix.mulVec]
    exact tendsto_finsetSum _ fun i _ ↦
      (tendsto_finsetSum _ fun j _ ↦ (h i j).mul_const (u j)).const_mul (u i)
  have h' := ((Complex.continuous_ofReal.tendsto _).comp hMean).mul_const Complex.I
  have h'' := ((Complex.continuous_ofReal.tendsto _).comp hQ).div_const (2 : ℂ)
  exact (Complex.continuous_exp.tendsto _).comp (h'.sub h'')

end NHBandPoisson
