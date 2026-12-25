module

public import NHBandPoisson.CrossoverMatrixPolynomialRemainder
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The positive diagonal exponential has a fourth-order matrix
polynomial approximation along each real logarithmic direction. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Asymptotics
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverDiagonalExponential (r : Fin k → ℝ) (t : ℝ) : M :=
  Matrix.diagonal fun i ↦ (Real.exp (t * r i) : ℂ)

def crossoverDiagonalExponentialPolynomial (r : Fin k → ℝ) : Polynomial M :=
  ∑ j ∈ Finset.range 5, monomial j
    (Matrix.diagonal fun i ↦ ((r i : ℂ) ^ j / (j.factorial : ℂ)))

theorem crossoverMatrixPolynomialEval_diagonalExp (r : Fin k → ℝ) (t : ℝ) :
    crossoverMatrixPolynomialEval (t : ℂ) (crossoverDiagonalExponentialPolynomial r) =
      Matrix.diagonal (fun i ↦ ∑ j ∈ Finset.range 5,
        ((t : ℂ) * (r i : ℂ)) ^ j / (j.factorial : ℂ)) := by
  classical
  ext i l
  unfold crossoverDiagonalExponentialPolynomial
  rw [map_sum]
  simp only [crossoverMatrixPolynomialEval_monomial, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hil : i = l
  · subst l
    simp only [ite_true, mul_pow, mul_div_assoc]
  · simp only [ite_eq_right hil, mul_zero, Finset.sum_const_zero]

theorem isBigO_crossoverDiagonalExponential_sub_polynomial (r : Fin k → ℝ) :
    (fun t : ℝ ↦ crossoverDiagonalExponential r t -
      crossoverMatrixPolynomialEval (t : ℂ) (crossoverDiagonalExponentialPolynomial r)) =O[𝓝 0]
      (fun t : ℝ ↦ (t : ℂ) ^ 5) := by
  have hScale (a : ℝ) : Tendsto (fun t : ℝ ↦ (t : ℂ) * (a : ℂ)) (𝓝 0) (𝓝 0) := by
    have h : Continuous (fun t : ℝ ↦ (t : ℂ) * (a : ℂ)) :=
      Complex.continuous_ofReal.mul_const _
    simpa only [Complex.ofReal_zero, zero_mul] using (h.continuousAt (x := (0 : ℝ))).tendsto
  have hExp (a : ℝ) :
      (fun t : ℝ ↦ ↑(Real.exp (t * a)) -
        ∑ j ∈ Finset.range 5, ((t : ℂ) * (a : ℂ)) ^ j / (j.factorial : ℂ)) =O[𝓝 0]
          (fun t : ℝ ↦ (t : ℂ) ^ 5) := by
    have h := (Complex.exp_sub_sum_range_isBigO_pow 5).comp_tendsto (hScale a)
    refine (h.trans ?_).congr_left fun t ↦ ?_
    · refine IsBigO.of_bound ‖(a : ℂ) ^ 5‖ (Eventually.of_forall fun t ↦ ?_)
      simp only [Function.comp_apply, mul_pow, norm_mul]
      exact (mul_comm _ _).le
    · simp only [Function.comp_apply, Complex.ofReal_exp, Complex.ofReal_mul]
  simp_rw [crossoverMatrixPolynomialEval_diagonalExp, crossoverDiagonalExponential]
  change (fun t : ℝ ↦ fun i j : Fin k ↦ _) =O[𝓝 0] _
  refine isBigO_pi.mpr fun i ↦ isBigO_pi.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.sub_apply, Matrix.diagonal_apply_eq] using hExp (r i)
  · simp only [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij, sub_self]
    exact isBigO_zero _ _

end NHBandPoisson
