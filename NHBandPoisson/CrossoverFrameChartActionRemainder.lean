module

public import NHBandPoisson.CrossoverFrameChartGramPolynomial

/-! The true frame chart likelihood has a fourth-order trace polynomial
in the logarithmic shear and diagonal directions. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Asymptotics
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ
local notation "X" => HermitianMatrixCoordinates k

private theorem crossoverMatrixPolynomialEval_zero_coeff (P : Polynomial M) :
    crossoverMatrixPolynomialEval 0 P = P.coeff 0 := by
  ext i j
  change (matPolyEquiv.symm P i j).eval 0 = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, matPolyEquiv_symm_apply_coeff]

private theorem crossoverDiagonalExponentialPolynomial_eval_zero (r : Fin k → ℝ) :
    crossoverMatrixPolynomialEval 0 (crossoverDiagonalExponentialPolynomial r) = 1 := by
  have h := crossoverMatrixPolynomialEval_diagonalExp r 0
  simp only [Complex.ofReal_zero, zero_mul] at h
  rw [h]
  have hSum : (∑ j ∈ Finset.range 5, (0 : ℂ) ^ j / (j.factorial : ℂ)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj
      simp [zero_pow hj]
    · simp
  rw [hSum, Matrix.diagonal_one]

private theorem crossoverFrameChartGramPolynomial_coeff_zero (x y : X) :
    (crossoverFrameChartGramPolynomial x y).coeff 0 = 0 := by
  rw [← crossoverMatrixPolynomialEval_zero_coeff]
  simp only [crossoverFrameChartGramPolynomial, crossoverFrameTriangularInversePolynomial,
    crossoverFrameTriangularInverseAdjointPolynomial, crossoverFrameTriangularPolynomial,
    crossoverFrameTriangularAdjointPolynomial, crossoverPositiveNeumannPolynomial,
    map_add, map_sub, map_smul, map_mul, map_one, crossoverDiagonalExponentialPolynomial_eval_zero,
    crossoverMatrixPolynomialEval_monomial, zero_pow (by decide : (1 : ℕ) ≠ 0),
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_pow (by decide : (3 : ℕ) ≠ 0),
    zero_pow (by decide : (4 : ℕ) ≠ 0), zero_smul, add_zero, sub_zero, mul_one]
  module

theorem isBigO_crossoverFrameChartGramDeviation (x y : X) :
    crossoverFrameChartGramDeviation x y =O[𝓝 (0 : ℝ)] (fun t ↦ (t : ℂ)) := by
  have hDiff := (isBigO_crossoverFrameChartGramDeviation_sub_polynomial x y).trans
    isBigO_crossoverParameter_fifth_le_linear
  refine hDiff.congr_of_sub.mpr ?_
  have hCoeff (i : ℕ) (hi : i < 1) : (crossoverFrameChartGramPolynomial x y).coeff i = 0 := by
    have hz : i = 0 := by omega
    simpa only [hz] using crossoverFrameChartGramPolynomial_coeff_zero x y
  simpa only [pow_one] using
    isBigO_crossoverMatrixPolynomialEval_of_coeff_zero (crossoverFrameChartGramPolynomial x y) 1 hCoeff

theorem complex_log_det_ginibreFrameTriangular_real_smul (t : ℝ) (x : X) :
    Complex.log (ginibreFrameTriangular (t • x)).det =
      ((t * (∑ i, x.1 i) / 2 : ℝ) : ℂ) := by
  rw [Matrix.det_of_isLowerTriangular _ (ginibreFrameTriangular_lower _)]
  simp only [ginibreFrameTriangular_diag, ← Complex.ofReal_prod, ← Real.exp_sum]
  rw [← Complex.ofReal_log (Real.exp_nonneg _), Real.log_exp]
  congr 1
  change (∑ i, t * x.1 i / 2) = _
  rw [← Finset.sum_div, ← Finset.mul_sum]

def crossoverFrameChartAction (q : ℝ) (x y : X) (t : ℝ) : ℂ :=
  crossoverComplexDeviationAction q (crossoverFrameChartGramDeviation x y t) +
    (2 / 3 : ℂ) * (Complex.log (ginibreFrameTriangular (t • x)).det -
      Complex.log (ginibreFrameTriangular (t • y)).det)

def crossoverFrameChartActionPolynomial (q : ℝ) (x y : X) : Polynomial M :=
  crossoverAngularTracePolynomial q (crossoverFrameChartGramPolynomial x y) +
    monomial 1 (Matrix.diagonal fun i ↦ (((x.1 i - y.1 i) / 3 : ℝ) : ℂ))

theorem isBigO_crossoverFrameChartAction_sub_tracePolynomial {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (x y : X) :
    (fun t : ℝ ↦ crossoverFrameChartAction q x y t -
      (crossoverMatrixPolynomialEval (t : ℂ) (crossoverFrameChartActionPolynomial q x y)).trace) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5) := by
  have h := isBigO_crossoverDeviationAction_sub_tracePolynomial hq hq'
    (crossoverFrameChartGramPolynomial x y) (isBigO_crossoverFrameChartGramDeviation x y)
    (isBigO_crossoverFrameChartGramDeviation_sub_polynomial x y)
  refine h.congr_left fun t ↦ ?_
  simp only [crossoverFrameChartAction, crossoverFrameChartActionPolynomial, map_add,
    crossoverMatrixPolynomialEval_monomial, pow_one, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Matrix.trace_diagonal, complex_log_det_ginibreFrameTriangular_real_smul]
  rw [← Complex.ofReal_sum, ← Finset.sum_div, Finset.sum_sub_distrib]
  push_cast
  ring

theorem isBigO_crossoverFrameChartAction_sub_degree_four {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (x y : X) :
    (fun t : ℝ ↦ crossoverFrameChartAction q x y t -
      ∑ j ∈ Finset.range 5, (t : ℂ) ^ j * ((crossoverFrameChartActionPolynomial q x y).coeff j).trace)
      =O[𝓝 0] (fun t ↦ (t : ℂ) ^ 5) :=
  (isBigO_crossoverFrameChartAction_sub_tracePolynomial hq hq' x y).triangle
    (isBigO_crossoverTracePolynomialEval_sub_initial_terms _ 5)

end NHBandPoisson
