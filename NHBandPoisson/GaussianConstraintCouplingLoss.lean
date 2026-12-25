module

public import NHBandPoisson.GaussianConstraintTraceLoss
public import NHBandPoisson.GaussianProperComplexRegression
public import NHBandPoisson.MultivariateGaussianCoordinateMoments

/-! The exact Gaussian projection couples the unrestricted and
conditioned samples with an expected squared error bounded by the
constraint dimension. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder ComplexOrder ComplexConjugate

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem gaussianConstraint_regression_covariance_eq
    {S : Matrix I I ℂ} {A : Matrix J I ℂ} (hS : S.IsHermitian)
    (hC : IsUnit (gaussianConstraintCovariance S A).det) :
    let P := gaussianConstraintResidual S A
    (1 - P) * S * (1 - P)ᴴ = S - P * S * Pᴴ := by
  intro P
  have hPS : P * S = P * S * Pᴴ := by
    rw [gaussianConstraintResidual_covariance_eq S A hC]
    change (1 - gaussianConstraintRegression S A * A) * S = _
    rw [Matrix.sub_mul, Matrix.one_mul]
  have hSP : S * Pᴴ = P * S * Pᴴ := by
    have h := congrArg Matrix.conjTranspose hPS
    simpa only [Matrix.conjTranspose_mul, hS.eq, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hSP, sub_self, sub_zero]
  exact congrArg (S - ·) hPS

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem trace_gaussianProperComplexRealCovariance (S : Matrix I I ℂ) :
    (gaussianProperComplexRealCovariance S).trace = S.trace.re := by
  simp only [gaussianProperComplexRealCovariance, Matrix.trace, Matrix.diag,
    Fintype.sum_prod_type, Matrix.smul_apply, gaussianComplexMatrixRealification,
    ite_true, smul_eq_mul, Fin.sum_univ_two, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

omit [Fintype J] [DecidableEq J] in
theorem integral_sq_gaussianProperComplex_coordinates
    {S : Matrix I I ℂ} (hS : S.PosSemidef) :
    (∑ i : I × Fin 2, ∫ x : EuclideanSpace ℝ (I × Fin 2), (x i) ^ 2 ∂gaussianProperComplex S) =
      S.trace.re := by
  simp_rw [gaussianProperComplex, integral_multivariateGaussian_coordinate_sq
    (posSemidef_gaussianProperComplexRealCovariance hS)]
  exact trace_gaussianProperComplexRealCovariance S

theorem gaussianMatrixReadout_sub_residual_apply
    (P : Matrix I I ℂ) (x : EuclideanSpace ℝ (I × Fin 2)) :
    gaussianMatrixReadout (gaussianComplexMatrixRealification (1 - P)) x =
      x - gaussianMatrixReadout (gaussianComplexMatrixRealification P) x := by
  have hSub : gaussianComplexMatrixRealification (1 - P) =
      1 - gaussianComplexMatrixRealification P := by
    rw [← gaussianComplexMatrixRealification_one]
    ext i j
    simp only [gaussianComplexMatrixRealification, Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
    split_ifs <;> ring
  rw [hSub]
  ext i
  simp only [gaussianMatrixReadout_eval, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    PiLp.sub_apply]

theorem sum_integral_sq_gaussianProperComplex_residual_coupling_le
    {S : Matrix I I ℂ} {A : Matrix J I ℂ} {M : ℝ}
    (hS : S.PosSemidef) (hUpper : ((M : ℂ) • (1 : Matrix I I ℂ) - S).PosSemidef)
    (hC : (gaussianConstraintCovariance S A).PosDef) :
    let P := gaussianConstraintResidual S A
    let R := gaussianMatrixReadout (gaussianComplexMatrixRealification P)
    (∑ i : I × Fin 2, ∫ x : EuclideanSpace ℝ (I × Fin 2), (x i - R x i) ^ 2
      ∂gaussianProperComplex S) ≤ M * Fintype.card J := by
  intro P R
  let D := 1 - P
  let T := gaussianMatrixReadout (gaussianComplexMatrixRealification D)
  have hD : (D * S * Dᴴ).PosSemidef := hS.mul_mul_conjTranspose_same D
  have hMap := gaussianProperComplex_map_matrix hS D
  have hEq (i : I × Fin 2) (x : EuclideanSpace ℝ (I × Fin 2)) : x i - R x i = T x i :=
    (congrArg (fun z : EuclideanSpace ℝ (I × Fin 2) ↦ z i)
      (gaussianMatrixReadout_sub_residual_apply P x)).symm
  simp_rw [hEq]
  have hPush (i : I × Fin 2) :
      (∫ x : EuclideanSpace ℝ (I × Fin 2), (T x i) ^ 2 ∂gaussianProperComplex S) =
      ∫ x : EuclideanSpace ℝ (I × Fin 2), (x i) ^ 2 ∂gaussianProperComplex (D * S * Dᴴ) := by
    rw [← hMap]
    have he : Continuous (fun z : EuclideanSpace ℝ (I × Fin 2) ↦ z i) :=
      (PiLp.proj 2 (fun _ : I × Fin 2 ↦ ℝ) i :
        EuclideanSpace ℝ (I × Fin 2) →L[ℝ] ℝ).continuous
    exact (integral_map_of_stronglyMeasurable T.continuous.measurable
      (he.pow 2).stronglyMeasurable).symm
  simp_rw [hPush]
  rw [integral_sq_gaussianProperComplex_coordinates hD,
    show D * S * Dᴴ = S - P * S * Pᴴ from gaussianConstraint_regression_covariance_eq hS.isHermitian
      ((Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit)]
  exact gaussianConstraint_covariance_trace_loss_le hS hUpper hC

end NHBandPoisson
