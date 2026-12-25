module

public import NHBandPoisson.GaussianCovarianceConvexComparison
public import NHBandPoisson.GaussianProjectionShiftStability
public import NHBandPoisson.RectangularGaussianMatrixLaw

/-! The linear exponential moment of a centered Gaussian with covariance at most a scalar matrix. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory WithLp Set
open scoped NNReal Matrix

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "E" => EuclideanSpace ℝ I
local notation "M" => Matrix I I ℝ

theorem integral_exp_multivariateGaussian_dual_le {v : ℝ≥0} {S : M}
    (hS : S.PosSemidef) (hCov : ((v:ℝ) • (1:M)-S).PosSemidef) (L : E →L[ℝ] ℝ) :
    let μ := multivariateGaussian (0:E) S
    Integrable (fun x ↦ Real.exp (L x)) μ ∧
      (∫ x, Real.exp (L x) ∂μ)≤Real.exp ((v:ℝ)/2*‖L‖^2) := by
  let a := Real.sqrt (v:ℝ)
  let A : M := a • 1
  let C := rectangularEuclideanLinear A
  let F (x : E) := Real.exp (L x)
  have ha : 0≤a := Real.sqrt_nonneg _
  have hA : A*Aᴴ=(v:ℝ) • (1:M) := by
    unfold A
    rw [Matrix.conjTranspose_smul,Matrix.conjTranspose_one,star_trivial,
      Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,smul_smul,← sq,
      Real.sq_sqrt v.coe_nonneg]
  have hC (x : E) : C x=a • x := by
    apply PiLp.ext
    intro i
    change (rectangularEuclideanLinear A x).ofLp i=a*x i
    rw [rectangularEuclideanLinear_apply]
    simp [A,Matrix.smul_mulVec]
  have hF : Continuous F := Real.continuous_exp.comp L.continuous
  have hFC : ConvexOn ℝ univ F := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ u w hu hw huw
    simpa only [F,map_add,map_smul,smul_eq_mul] using
      convexOn_exp.2 (mem_univ (L x)) (mem_univ (L y)) hu hw huw
  have hEq (x : E) : F (C x)=Real.exp ((a • L) x) := by
    rw [hC]
    simp [F]
  have hVar : ‖a • L‖^2/2=(v:ℝ)/2*‖L‖^2 := by
    rw [norm_smul,Real.norm_of_nonneg ha,mul_pow,Real.sq_sqrt v.coe_nonneg]
    ring
  have hMap : (stdGaussian E).map C=multivariateGaussian (0:E) ((v:ℝ) • (1:M)) := by
    rw [← hA]
    exact map_stdGaussian_rectangularEuclideanLinear A
  have hν : Integrable F (multivariateGaussian (0:E) ((v:ℝ) • (1:M))) ∧
      (∫ x, F x ∂multivariateGaussian (0:E) ((v:ℝ) • (1:M))) =
        Real.exp ((v:ℝ)/2*‖L‖^2) := by
    rw [← hMap,integrable_map_measure hF.aestronglyMeasurable C.continuous.measurable.aemeasurable,
      integral_map C.continuous.measurable.aemeasurable hF.aestronglyMeasurable]
    have hCompose : F ∘ C=fun x ↦ Real.exp ((a • L) x) := funext hEq
    simp only [hCompose,hEq,← hVar]
    exact integral_exp_stdGaussian_dual (a • L)
  have hSum : S+((v:ℝ) • (1:M)-S)=(v:ℝ) • (1:M) := by abel
  have h := integral_le_of_multivariateGaussian_covariance_add hS hCov hF hFC
    (fun _ ↦ Real.exp_nonneg _)
    (show Integrable F (multivariateGaussian (0:E) (S+_)) by rw [hSum]; exact hν.1)
  rw [hSum,hν.2] at h
  exact h

end NHBandPoisson
