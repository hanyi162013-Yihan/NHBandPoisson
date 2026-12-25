module

public import NHBandPoisson.SquaredComplexGaussianCovarianceLaplace
public import Mathlib.RingTheory.Complex
public import Mathlib.RingTheory.Norm.Transitivity

/-! Restricting scalars from complex to real squares the modulus of
the determinant. This converts the real Gaussian factor into the
complex Gram determinant formula. -/

@[expose] public section

noncomputable section

open Function
open scoped Matrix NNReal

namespace NHBandPoisson

variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 2000000 in
theorem det_realCovarianceOfComplexGram_one (G : Matrix I I ℂ) :
    (realCovarianceOfComplexGram 1 G).det = Complex.normSq G.det := by
  let f := Matrix.toLin' G
  let b := Pi.basisFun ℂ I
  let B := Complex.basisOneI.smulTower' b
  have hMat : f.toMatrix b b = G := by
    change LinearMap.toMatrix' f = G
    exact LinearMap.toMatrix'_toLin' G
  have hReal : (f.restrictScalars ℝ).toMatrix B B = realCovarianceOfComplexGram 1 G := by
    unfold B
    rw [LinearMap.restrictScalars_toMatrix, hMat]
    ext ⟨i, p⟩ ⟨j, q⟩
    change Algebra.leftMulMatrix Complex.basisOneI (G i j) p q = _
    rw [Algebra.leftMulMatrix_complex]
    fin_cases p <;> fin_cases q <;> simp [realCovarianceOfComplexGram]
  rw [← hReal, LinearMap.det_toMatrix, LinearMap.det_restrictScalars, Algebra.norm_complex_apply,
    show f.det = G.det from LinearMap.det_toLin' G]

set_option maxHeartbeats 1800000 in
theorem realCovarianceOfComplexGram_one_add_diagonal_mul
    (G : Matrix I I ℂ) (s : I → ℝ≥0) :
    1 + (2 : ℝ) • (Matrix.diagonal (fun p : I × Fin 2 ↦ (s p.1 : ℝ)) * realCovarianceOfComplexGram (1 / 2) G) =
      realCovarianceOfComplexGram 1 (1 + Matrix.diagonal (fun j ↦ ((s j : ℝ) : ℂ)) * G) := by
  ext ⟨i, p⟩ ⟨j, q⟩
  fin_cases p <;> fin_cases q <;> by_cases h : i = j <;>
    simp [realCovarianceOfComplexGram, Matrix.diagonal_mul, Matrix.one_apply, h,
      Complex.mul_re, Complex.mul_im, NNReal.coe_div] <;> ring

theorem squaredComplexGaussianLaplaceFactor_eq_complex_det_of_realification
    (K : GaussianCovarianceCone (I × Fin 2)) (G : Matrix I I ℂ) (s : I → ℝ≥0)
    (hK : K.val = realCovarianceOfComplexGram (1 / 2) G) :
    squaredComplexGaussianLaplaceFactor K s =
      ‖(1 + Matrix.diagonal (fun j ↦ ((s j : ℝ) : ℂ)) * G).det‖⁻¹ := by
  rw [squaredComplexGaussianLaplaceFactor_eq_covariance_det, hK,
    realCovarianceOfComplexGram_one_add_diagonal_mul,
    det_realCovarianceOfComplexGram_one, ← Complex.sq_norm, Real.sqrt_sq (norm_nonneg _)]

theorem squaredComplexGaussianLaplaceFactor_eq_complexGram_det
    {J : Type*} [Fintype J] (a : I → J → ℂ) (s : I → ℝ≥0) :
    squaredComplexGaussianLaplaceFactor (complexProjectionCovarianceCone (1 / 2) a) s =
      ‖(1 + Matrix.diagonal (fun j ↦ ((s j : ℝ) : ℂ)) * complexProjectionGram a).det‖⁻¹ :=
  squaredComplexGaussianLaplaceFactor_eq_complex_det_of_realification _ _ s
    (complexProjectionRealCovariance_eq_complexGram (1 / 2) a)

end NHBandPoisson
