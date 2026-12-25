module

public import NHBandPoisson.CrossoverFrameChartPolynomial
public import NHBandPoisson.CrossoverPositiveLocalAnalyticRemainder
public import NHBandPoisson.GinibrePositiveFrameSmoothAction

/-! The exact adjacent Gram deviation in the frame chart has a
fourth-order polynomial approximation in the logarithmic coordinates. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Asymptotics
open scoped Matrix.Norms.Elementwise Topology ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

theorem conjTranspose_crossoverDiagonalExponential (r : Fin k → ℝ) (t : ℝ) :
    (crossoverDiagonalExponential r t)ᴴ = crossoverDiagonalExponential r t := by
  unfold crossoverDiagonalExponential
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  exact Complex.conj_ofReal _

def crossoverFrameTriangularAdjointPolynomial (x : X) : Polynomial M :=
  crossoverDiagonalExponentialPolynomial (fun i ↦ x.1 i / 2) *
    crossoverPositiveNeumannPolynomial (-(ginibreFrameShear x)ᴴ)

def crossoverFrameTriangularInverseAdjointPolynomial (x : X) : Polynomial M :=
  (1 + monomial 1 (-(ginibreFrameShear x)ᴴ)) *
    crossoverDiagonalExponentialPolynomial (-(fun i ↦ x.1 i / 2))

theorem isBigO_ginibreFrameTriangular_adjoint_sub_polynomial (x : X) :
    (fun t : ℝ ↦ (ginibreFrameTriangular (t • x))ᴴ -
      crossoverMatrixPolynomialEval (t : ℂ) (crossoverFrameTriangularAdjointPolynomial x)) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5) := by
  simp_rw [ginibreFrameTriangular_real_smul_eq_polynomial_factors, Matrix.conjTranspose_mul,
    conjTranspose_crossoverDiagonalExponential, Matrix.conjTranspose_nonsing_inv,
    conjTranspose_crossoverMatrixAffine, Matrix.conjTranspose_neg, crossoverFrameTriangularAdjointPolynomial]
  exact isBigO_matrix_product_sub_polynomial_eval _ _ 5
    (isBigO_crossoverDiagonalExponential_sub_polynomial _)
    (isBigO_crossoverMatrixAffine_inv_sub_neumann _)

theorem isBigO_ginibreFrameTriangular_inv_adjoint_sub_polynomial (x : X) :
    (fun t : ℝ ↦ ((ginibreFrameTriangular (t • x))⁻¹)ᴴ -
      crossoverMatrixPolynomialEval (t : ℂ) (crossoverFrameTriangularInverseAdjointPolynomial x)) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5) := by
  simp_rw [ginibreFrameTriangular_inv_real_smul_eq_polynomial_factors, Matrix.conjTranspose_mul,
    conjTranspose_crossoverDiagonalExponential, conjTranspose_crossoverMatrixAffine,
    Matrix.conjTranspose_neg, crossoverFrameTriangularInverseAdjointPolynomial]
  refine isBigO_matrix_product_sub_polynomial_eval _ _ 5 ?_ (isBigO_crossoverDiagonalExponential_sub_polynomial _)
  simp only [crossoverMatrixPolynomialEval_monomial_one_add, sub_self]
  exact isBigO_zero _ _

def crossoverFrameChartGramDeviation (x y : X) (t : ℝ) : M :=
  let g := ginibreFrameTriangular (t • x)
  let h := ginibreFrameTriangular (t • y)
  (1 / 3 : ℂ) • (g⁻¹ * (g⁻¹)ᴴ + 1 + h * hᴴ) - 1

def crossoverFrameChartGramPolynomial (x y : X) : Polynomial M :=
  (1 / 3 : ℂ) • (crossoverFrameTriangularInversePolynomial x *
      crossoverFrameTriangularInverseAdjointPolynomial x + 1 +
    crossoverFrameTriangularPolynomial y * crossoverFrameTriangularAdjointPolynomial y) - 1

theorem crossoverFrameChartGramDeviation_eq_framePairDeviation
    (x y : HermitianMatrixCoordinates (k + 1)) (t : ℝ) :
    crossoverFrameChartGramDeviation x y t = ginibreFramePairDeviation (t • y, t • x) := by
  unfold crossoverFrameChartGramDeviation ginibreFramePairDeviation ginibrePositiveGramDeviation
  dsimp only
  rw [Matrix.conjTranspose_nonsing_inv, add_sub_cancel, Matrix.mul_inv_rev]
  module

theorem isBigO_crossoverFrameChartGramDeviation_sub_polynomial (x y : X) :
    (fun t : ℝ ↦ crossoverFrameChartGramDeviation x y t -
      crossoverMatrixPolynomialEval (t : ℂ) (crossoverFrameChartGramPolynomial x y)) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5) := by
  have h₁ := isBigO_matrix_product_sub_polynomial_eval _ _ 5
    (isBigO_ginibreFrameTriangular_inv_sub_polynomial x)
    (isBigO_ginibreFrameTriangular_inv_adjoint_sub_polynomial x)
  have h₂ := isBigO_matrix_product_sub_polynomial_eval _ _ 5
    (isBigO_ginibreFrameTriangular_sub_polynomial y)
    (isBigO_ginibreFrameTriangular_adjoint_sub_polynomial y)
  refine ((h₁.add h₂).const_smul_left (1 / 3 : ℂ)).congr_left fun t ↦ ?_
  unfold crossoverFrameChartGramDeviation crossoverFrameChartGramPolynomial
  simp only [Pi.smul_apply, map_mul, map_add, map_sub, map_smul, map_one]
  module

end NHBandPoisson
