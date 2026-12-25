module

public import NHBandPoisson.CrossoverDiagonalExponentialRemainder
public import NHBandPoisson.CrossoverAffineInverseRemainder
public import NHBandPoisson.GinibreFrameTriangularChart

/-! Fourth-order polynomial expansions of the actual frame chart and
its inverse, in the paper's logarithmic diagonal and shear coordinates. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Asymptotics
open scoped Matrix.Norms.Elementwise Topology ComplexConjugate

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

theorem isBigO_matrix_product_sub_polynomial_eval {A B : ℝ → M}
    (P Q : Polynomial M) (n : ℕ)
    (hA : (fun t ↦ A t - crossoverMatrixPolynomialEval (t : ℂ) P) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ n))
    (hB : (fun t ↦ B t - crossoverMatrixPolynomialEval (t : ℂ) Q) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ n)) :
    (fun t ↦ A t * B t - crossoverMatrixPolynomialEval (t : ℂ) (P * Q)) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ n) := by
  let E (P : Polynomial M) (t : ℝ) := crossoverMatrixPolynomialEval (t : ℂ) P
  have hBound (R : Polynomial M) : E R =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℂ)) :=
    ((continuous_crossoverMatrixPolynomialEval R).comp Complex.continuous_ofReal).continuousAt.isBigO
  have hPow : (fun t : ℝ ↦ (t : ℂ) ^ n) =O[𝓝 0] (fun _ ↦ (1 : ℂ)) :=
    (Complex.continuous_ofReal.pow n).continuousAt.isBigO
  have hBB : B =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℂ)) :=
    ((hB.trans hPow).congr_of_sub).2 (hBound Q)
  have h₁ := (isBigO_matrix_mul_entrywise hA hBB).congr_right (fun _ ↦ mul_one _)
  have h₂ := (isBigO_matrix_mul_entrywise (hBound P) hB).congr_right (fun _ ↦ one_mul _)
  refine (h₁.add h₂).congr_left fun t ↦ ?_
  rw [map_mul]
  noncomm_ring

theorem ginibreFrameShear_real_smul (t : ℝ) (x : X) :
    ginibreFrameShear (t • x) = (t : ℂ) • ginibreFrameShear x := by
  ext i j
  by_cases h : j < i
  · simp [ginibreFrameShear, h, Complex.real_smul, Matrix.smul_apply, smul_eq_mul]
  · simp [ginibreFrameShear, h, Matrix.smul_apply]

theorem ginibreFrameDiagonal_real_smul_eq_exponential (t : ℝ) (x : X) :
    ginibreFrameDiagonal (t • x) = crossoverDiagonalExponential (fun i ↦ x.1 i / 2) t := by
  unfold ginibreFrameDiagonal crossoverDiagonalExponential
  congr 1
  funext i
  change (Real.exp (t * x.1 i / 2) : ℂ) = (Real.exp (t * (x.1 i / 2)) : ℂ)
  congr 2
  ring

theorem crossoverDiagonalExponential_inv (r : Fin k → ℝ) (t : ℝ) :
    (crossoverDiagonalExponential r t)⁻¹ = crossoverDiagonalExponential (-r) t := by
  apply Matrix.inv_eq_right_inv
  unfold crossoverDiagonalExponential
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  rw [← Complex.ofReal_mul, ← Real.exp_add, Pi.neg_apply, mul_neg, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one]

theorem ginibreFrameTriangular_real_smul_eq_polynomial_factors (t : ℝ) (x : X) :
    ginibreFrameTriangular (t • x) =
      (crossoverMatrixAffine (-ginibreFrameShear x) t)⁻¹ *
        crossoverDiagonalExponential (fun i ↦ x.1 i / 2) t := by
  simp [ginibreFrameTriangular, ginibreFrameShear_real_smul, ginibreFrameDiagonal_real_smul_eq_exponential,
    crossoverMatrixAffine, sub_eq_add_neg, smul_neg]

theorem ginibreFrameTriangular_inv_real_smul_eq_polynomial_factors (t : ℝ) (x : X) :
    (ginibreFrameTriangular (t • x))⁻¹ =
      crossoverDiagonalExponential (-(fun i ↦ x.1 i / 2)) t *
        crossoverMatrixAffine (-ginibreFrameShear x) t := by
  have hUnit : IsUnit (crossoverMatrixAffine (-ginibreFrameShear x) t).det := by
    simpa only [crossoverMatrixAffine, ginibreFrameShear_real_smul, smul_neg, sub_eq_add_neg] using
      (show IsUnit ((1 : M) - ginibreFrameShear (t • x)).det by
        rw [det_one_sub_ginibreFrameShear]; exact isUnit_one)
  rw [ginibreFrameTriangular_real_smul_eq_polynomial_factors, Matrix.mul_inv_rev,
    crossoverDiagonalExponential_inv, Matrix.nonsing_inv_nonsing_inv _ hUnit]

def crossoverFrameTriangularPolynomial (x : X) : Polynomial M :=
  crossoverPositiveNeumannPolynomial (-ginibreFrameShear x) *
    crossoverDiagonalExponentialPolynomial (fun i ↦ x.1 i / 2)

def crossoverFrameTriangularInversePolynomial (x : X) : Polynomial M :=
  crossoverDiagonalExponentialPolynomial (-(fun i ↦ x.1 i / 2)) *
    (1 + monomial 1 (-ginibreFrameShear x))

theorem isBigO_ginibreFrameTriangular_sub_polynomial (x : X) :
    (fun t : ℝ ↦ ginibreFrameTriangular (t • x) -
      crossoverMatrixPolynomialEval (t : ℂ) (crossoverFrameTriangularPolynomial x)) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5) := by
  simp_rw [ginibreFrameTriangular_real_smul_eq_polynomial_factors, crossoverFrameTriangularPolynomial]
  exact isBigO_matrix_product_sub_polynomial_eval _ _ 5
    (isBigO_crossoverMatrixAffine_inv_sub_neumann _) (isBigO_crossoverDiagonalExponential_sub_polynomial _)

theorem isBigO_ginibreFrameTriangular_inv_sub_polynomial (x : X) :
    (fun t : ℝ ↦ (ginibreFrameTriangular (t • x))⁻¹ -
      crossoverMatrixPolynomialEval (t : ℂ) (crossoverFrameTriangularInversePolynomial x)) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5) := by
  simp_rw [ginibreFrameTriangular_inv_real_smul_eq_polynomial_factors,
    crossoverFrameTriangularInversePolynomial]
  refine isBigO_matrix_product_sub_polynomial_eval _ _ 5
    (isBigO_crossoverDiagonalExponential_sub_polynomial _) ?_
  simp only [crossoverMatrixPolynomialEval_monomial_one_add, sub_self]
  exact isBigO_zero _ _

end NHBandPoisson
