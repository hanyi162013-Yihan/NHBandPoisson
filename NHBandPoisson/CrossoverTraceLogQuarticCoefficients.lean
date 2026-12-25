module

public import NHBandPoisson.GinibreLogDetTaylor
public import Mathlib.Algebra.Polynomial.Coeff

/-! The cubic and quartic coefficients of the log determinant plus
inverse trace after substituting a matrix-valued deviation series. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverQuarticDeviation (B₁ B₂ B₃ B₄ : M) : Polynomial M :=
  monomial 1 B₁ + monomial 2 B₂ + monomial 3 B₃ + monomial 4 B₄

def crossoverAngularTracePolynomial (q : ℝ) (E : Polynomial M) : Polynomial M :=
  (1 - (q : ℂ)) • E + ((q : ℂ) - 1 / 2) • E ^ 2 +
    (1 / 3 - (q : ℂ)) • E ^ 3 + ((q : ℂ) - 1 / 4) • E ^ 4

private theorem coeff_mul_monomial_if (P : Polynomial M) (r : M) (d n : ℕ) :
    (P * monomial d r).coeff n = if d ≤ n then P.coeff (n - d) * r else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc, Polynomial.coeff_mul_X_pow',
    Polynomial.coeff_mul_C]

private theorem coeff_crossoverQuarticDeviation (B₁ B₂ B₃ B₄ : M) (n : ℕ) :
    (crossoverQuarticDeviation B₁ B₂ B₃ B₄).coeff n =
      (if 1 = n then B₁ else 0) + (if 2 = n then B₂ else 0) +
      (if 3 = n then B₃ else 0) + (if 4 = n then B₄ else 0) := by
  simp only [crossoverQuarticDeviation, Polynomial.coeff_add, Polynomial.coeff_monomial]

private theorem coeff_mul_crossoverQuarticDeviation (P : Polynomial M) (B₁ B₂ B₃ B₄ : M) (n : ℕ) :
    (P * crossoverQuarticDeviation B₁ B₂ B₃ B₄).coeff n =
      (if 1 ≤ n then P.coeff (n - 1) * B₁ else 0) +
      (if 2 ≤ n then P.coeff (n - 2) * B₂ else 0) +
      (if 3 ≤ n then P.coeff (n - 3) * B₃ else 0) +
      (if 4 ≤ n then P.coeff (n - 4) * B₄ else 0) := by
  simp only [crossoverQuarticDeviation, mul_add, Polynomial.coeff_add, coeff_mul_monomial_if]

set_option maxHeartbeats 9000000 in
theorem trace_coeff_crossoverAngularTracePolynomial_three
    (q : ℝ) (B₁ B₂ B₃ B₄ : M) :
    ((crossoverAngularTracePolynomial q (crossoverQuarticDeviation B₁ B₂ B₃ B₄)).coeff 3).trace =
      (1 - (q : ℂ)) * B₃.trace +
        2 * ((q : ℂ) - 1 / 2) * (B₁ * B₂).trace +
        (1 / 3 - (q : ℂ)) * (B₁ ^ 3).trace := by
  let D := crossoverQuarticDeviation B₁ B₂ B₃ B₄
  have h₁ : D.coeff 3 = B₃ := by norm_num [D, crossoverQuarticDeviation, Polynomial.coeff_monomial]
  have h₂ : (D ^ 2).coeff 3 = B₂ * B₁ + B₁ * B₂ := by
    norm_num [D, pow_succ, coeff_mul_crossoverQuarticDeviation, coeff_crossoverQuarticDeviation]
  have h₃ : (D ^ 3).coeff 3 = B₁ ^ 3 := by
    norm_num [D, pow_succ, coeff_mul_crossoverQuarticDeviation, coeff_crossoverQuarticDeviation]
  have h₄ : (D ^ 4).coeff 3 = 0 := by
    norm_num [D, pow_succ, coeff_mul_crossoverQuarticDeviation, coeff_crossoverQuarticDeviation]
  change ((crossoverAngularTracePolynomial q D).coeff 3).trace = _
  simp only [crossoverAngularTracePolynomial, Polynomial.coeff_smul, Polynomial.coeff_add,
    h₁, h₂, h₃, h₄, smul_zero, add_zero,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm B₂ B₁]
  ring

set_option maxHeartbeats 9500000 in
theorem trace_coeff_crossoverAngularTracePolynomial_four
    (q : ℝ) (B₁ B₂ B₃ B₄ : M) :
    ((crossoverAngularTracePolynomial q (crossoverQuarticDeviation B₁ B₂ B₃ B₄)).coeff 4).trace =
      (1 - (q : ℂ)) * B₄.trace +
        ((q : ℂ) - 1 / 2) * (2 * (B₁ * B₃).trace + (B₂ ^ 2).trace) +
        3 * (1 / 3 - (q : ℂ)) * (B₁ ^ 2 * B₂).trace +
        ((q : ℂ) - 1 / 4) * (B₁ ^ 4).trace := by
  let D := crossoverQuarticDeviation B₁ B₂ B₃ B₄
  have h₁ : D.coeff 4 = B₄ := by norm_num [D, crossoverQuarticDeviation, Polynomial.coeff_monomial]
  have h₂ : (D ^ 2).coeff 4 = B₃ * B₁ + B₂ ^ 2 + B₁ * B₃ := by
    norm_num [D, pow_succ, coeff_mul_crossoverQuarticDeviation, coeff_crossoverQuarticDeviation]
  have h₃ : (D ^ 3).coeff 4 = (B₂ * B₁ + B₁ * B₂) * B₁ + B₁ ^ 2 * B₂ := by
    norm_num [D, pow_succ, coeff_mul_crossoverQuarticDeviation, coeff_crossoverQuarticDeviation]
  have h₄ : (D ^ 4).coeff 4 = B₁ ^ 4 := by
    norm_num [D, pow_succ, coeff_mul_crossoverQuarticDeviation, coeff_crossoverQuarticDeviation]
  have hCycle₁ : (B₂ * B₁ * B₁).trace = (B₁ ^ 2 * B₂).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, pow_two]
  have hCycle₂ : (B₁ * B₂ * B₁).trace = (B₁ ^ 2 * B₂).trace := by
    rw [Matrix.trace_mul_comm (B₁ * B₂) B₁, ← Matrix.mul_assoc, pow_two]
  change ((crossoverAngularTracePolynomial q D).coeff 4).trace = _
  simp only [crossoverAngularTracePolynomial, Polynomial.coeff_smul, Polynomial.coeff_add,
    h₁, h₂, h₃, h₄, Matrix.trace_add, Matrix.trace_smul,
    smul_eq_mul, Matrix.add_mul, Matrix.trace_mul_comm B₃ B₁, hCycle₁, hCycle₂]
  ring

end NHBandPoisson
