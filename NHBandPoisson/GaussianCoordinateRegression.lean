module

public import NHBandPoisson.MultivariateGaussianCoordinateLimit
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! In a finite Gaussian vector, subtracting the regression onto selected
coordinates leaves a residual independent of those coordinates. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix BigOperators

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def gaussianCoordinateRegression (A : Matrix I I ℝ) (e : J → I) : Matrix I J ℝ :=
  (A.submatrix id e) * (A.submatrix e e)⁻¹

def gaussianCoordinateResidual (A : Matrix I I ℝ) (e : J → I) (x : I → ℝ) : I → ℝ :=
  x - gaussianCoordinateRegression A e *ᵥ (x ∘ e)

omit [Fintype I] [DecidableEq I] in
theorem continuous_gaussianCoordinateResidual (A : Matrix I I ℝ) (e : J → I) :
    Continuous (gaussianCoordinateResidual A e) := by
  unfold gaussianCoordinateResidual Matrix.mulVec dotProduct
  simp only [Function.comp_apply]
  fun_prop

omit [Fintype I] [DecidableEq I] in
theorem gaussianCoordinateRegression_mul_submatrix (A : Matrix I I ℝ) (e : J → I)
    (h : IsUnit (A.submatrix e e).det) :
    gaussianCoordinateRegression A e * A.submatrix e e = A.submatrix id e := by
  unfold gaussianCoordinateRegression
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

theorem indepFun_gaussianCoordinateResidual (u : EuclideanSpace ℝ I) {A : Matrix I I ℝ}
    (hA : A.PosSemidef) (e : J → I) (hDet : IsUnit (A.submatrix e e).det) :
    IndepFun (fun x : EuclideanSpace ℝ I ↦ gaussianCoordinateResidual A e x.ofLp)
      (fun x : EuclideanSpace ℝ I ↦ x.ofLp ∘ e) (multivariateGaussian u A) := by
  let μ := multivariateGaussian u A
  let B := gaussianCoordinateRegression A e
  let P (x : EuclideanSpace ℝ I) (j : J) := x (e j)
  let G (x : EuclideanSpace ℝ I) := x.ofLp - B *ᵥ P x
  have hG (x : EuclideanSpace ℝ I) (i : I) : G x i = x i - ∑ j, B i j * x (e j) := rfl
  let L : EuclideanSpace ℝ I →ₗ[ℝ] ((I → ℝ) × (J → ℝ)) :=
    { toFun := fun x ↦ (G x, P x)
      map_add' := by
        intro x y
        apply Prod.ext
        · funext i
          change G (x + y) i = G x i + G y i
          simp only [hG, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
          ring
        · rfl
      map_smul' := by
        intro c x
        apply Prod.ext
        · funext i
          change G (c • x) i = c * G x i
          simp only [hG, PiLp.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]
          ring
        · rfl }
  have hLaw : HasGaussianLaw (fun x ↦ (G x, P x)) μ := by
    let _ : IsGaussian μ := by unfold μ; infer_instance
    exact IsGaussian.hasGaussianLaw_id.map_fun L.toContinuousLinearMap
  change IndepFun G P μ
  refine HasGaussianLaw.indepFun_of_covariance_eval
    (X := fun i x ↦ G x i) (Y := fun j x ↦ P x j) hLaw fun i j ↦ ?_
  have hEval (i : I) : MemLp (fun x : EuclideanSpace ℝ I ↦ x i) 2 μ := by
    let _ : IsGaussian μ := by unfold μ; infer_instance
    exact (IsGaussian.hasGaussianLaw_id.map_fun (EuclideanSpace.proj i)).memLp_two
  have hSum (k : J) : MemLp (fun x : EuclideanSpace ℝ I ↦ B i k * x (e k)) 2 μ :=
    (hEval (e k)).const_mul _
  simp_rw [hG]
  change cov[fun x : EuclideanSpace ℝ I ↦ x i - ∑ k, B i k * x (e k),
    fun x : EuclideanSpace ℝ I ↦ x (e j); μ] = 0
  have hSumLp : MemLp (fun x : EuclideanSpace ℝ I ↦ ∑ k : J, B i k * x (e k)) 2 μ := by
    exact memLp_finsetSum Finset.univ (fun k _ ↦ hSum k)
  rw [covariance_fun_sub_left (hEval i) hSumLp (hEval (e j)),
    covariance_fun_sum_left hSum (hEval (e j))]
  have hCov (l k : I) : cov[fun x : EuclideanSpace ℝ I ↦ x l, fun x ↦ x k; μ] = A l k :=
    covariance_eval_multivariateGaussian hA l k
  rw [hCov]
  have hTerm (k : J) :
      cov[fun x : EuclideanSpace ℝ I ↦ B i k * x (e k), fun x ↦ x (e j); μ] =
        B i k * A (e k) (e j) :=
    (covariance_const_mul_left (B i k)).trans (congrArg (B i k * ·) (hCov (e k) (e j)))
  simp only [hTerm]
  have he := congrArg (fun D : Matrix I J ℝ ↦ D i j) (gaussianCoordinateRegression_mul_submatrix A e hDet)
  change (∑ k, B i k * A (e k) (e j)) = A i (e j) at he
  rw [he, sub_self]

omit [Fintype I] [DecidableEq I] in
theorem continuous_gaussianCoordinateRegression_mulVec (A : Matrix I I ℝ) (e : J → I) :
    Continuous (fun x : J → ℝ ↦ gaussianCoordinateRegression A e *ᵥ x) := by
  unfold Matrix.mulVec dotProduct
  fun_prop

omit [DecidableEq I] [DecidableEq J] in
theorem sum_abs_matrix_mulVec_le_of_columnBound {B : Matrix I J ℝ} {K : ℝ}
    (hB : ∀ j, (∑ i, |B i j|) ≤ K) (x : J → ℝ) :
    (∑ i, |(B *ᵥ x) i|) ≤ K * ∑ j, |x j| := by
  calc
    _ ≤ ∑ i, ∑ j, |B i j| * |x j| := Finset.sum_le_sum fun i _ ↦ by
      unfold Matrix.mulVec dotProduct
      simpa only [abs_mul] using (Finset.abs_sum_le_sum_abs (fun j ↦ B i j * x j) Finset.univ)
    _ = ∑ j, (∑ i, |B i j|) * |x j| := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ ∑ j, K * |x j| := Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (hB j) (abs_nonneg _)
    _ = _ := (Finset.mul_sum _ _ _).symm

end NHBandPoisson
