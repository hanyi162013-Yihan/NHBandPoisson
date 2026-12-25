module

public import NHBandPoisson.GaussianConstraintCovariance
public import NHBandPoisson.GaussianComplexMatrixRealification
public import NHBandPoisson.GaussianMatrixReadout

/-! A proper complex Gaussian splits into its linear constraint and an
independent regression residual. The two covariance matrices are explicit. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder

namespace NHBandPoisson

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def gaussianProperComplexRealCovariance (S : Matrix I I ℂ) :
    Matrix (I × Fin 2) (I × Fin 2) ℝ :=
  (1/2:ℝ) • gaussianComplexMatrixRealification S

def gaussianProperComplex (S : Matrix I I ℂ) : Measure (EuclideanSpace ℝ (I × Fin 2)) :=
  multivariateGaussian 0 (gaussianProperComplexRealCovariance S)

theorem posSemidef_gaussianProperComplexRealCovariance {S : Matrix I I ℂ}
    (hS : S.PosSemidef) : (gaussianProperComplexRealCovariance S).PosSemidef :=
  (posSemidef_gaussianComplexMatrixRealification hS).smul (by norm_num)

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem gaussianProperComplexRealCovariance_readout (S : Matrix I I ℂ) (A B : Matrix J I ℂ) :
    gaussianComplexMatrixRealification A*gaussianProperComplexRealCovariance S*
      (gaussianComplexMatrixRealification B)ᵀ =
      gaussianProperComplexRealCovariance (A*S*Bᴴ) := by
  rw [← gaussianComplexMatrixRealification_conjTranspose]
  unfold gaussianProperComplexRealCovariance
  rw [Matrix.mul_smul,Matrix.smul_mul,
    ← gaussianComplexMatrixRealification_mul,← gaussianComplexMatrixRealification_mul]

theorem gaussianProperComplex_map_matrix {S : Matrix I I ℂ} (hS : S.PosSemidef)
    (A : Matrix J I ℂ) :
    (gaussianProperComplex S).map (gaussianMatrixReadout (gaussianComplexMatrixRealification A)) =
      gaussianProperComplex (A*S*Aᴴ) := by
  unfold gaussianProperComplex
  rw [multivariateGaussian_map_gaussianMatrixReadout _
    (posSemidef_gaussianProperComplexRealCovariance hS),
    gaussianProperComplexRealCovariance_readout,map_zero]

theorem indepFun_gaussianProperComplex_residual_constraint {S : Matrix I I ℂ} (hS : S.PosSemidef)
    (A : Matrix J I ℂ) (hC : (gaussianConstraintCovariance S A).PosDef) :
    let P := gaussianConstraintResidual S A
    let R := gaussianMatrixReadout (gaussianComplexMatrixRealification P)
    let Q := gaussianMatrixReadout (gaussianComplexMatrixRealification A)
    IndepFun (fun x ↦ (R x).ofLp) (fun x ↦ (Q x).ofLp) (gaussianProperComplex S) := by
  intro P R Q
  apply indepFun_gaussianMatrixReadout_of_cross_zero _
    (posSemidef_gaussianProperComplexRealCovariance hS)
  have hD := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  have hz : P*S*Aᴴ=0 := gaussianConstraintResidual_cross_eq_zero S A hD
  rw [← gaussianComplexMatrixRealification_conjTranspose,gaussianProperComplexRealCovariance,
    Matrix.mul_smul,Matrix.smul_mul,← gaussianComplexMatrixRealification_mul,
    ← gaussianComplexMatrixRealification_mul,hz,gaussianComplexMatrixRealification_zero,smul_zero]

theorem gaussianProperComplex_regression_pushforwards {S : Matrix I I ℂ} (hS : S.PosSemidef)
    (A : Matrix J I ℂ) (hC : (gaussianConstraintCovariance S A).PosDef) :
    let P := gaussianConstraintResidual S A
    let R := gaussianMatrixReadout (gaussianComplexMatrixRealification P)
    let Q := gaussianMatrixReadout (gaussianComplexMatrixRealification A)
    (gaussianProperComplex S).map R =
        gaussianProperComplex (S-gaussianConstraintRegression S A*A*S) ∧
      (gaussianProperComplex S).map Q = gaussianProperComplex (gaussianConstraintCovariance S A) := by
  intro P R Q
  have hD := (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
  exact ⟨(gaussianProperComplex_map_matrix hS P).trans
    (congrArg gaussianProperComplex (gaussianConstraintResidual_covariance_eq S A hD)),
      gaussianProperComplex_map_matrix hS A⟩

end NHBandPoisson
