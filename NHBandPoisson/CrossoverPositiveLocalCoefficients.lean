module

public import NHBandPoisson.CrossoverTraceLogQuarticCoefficients

/-! The positive local action's cubic and quartic coefficients in
the two adjacent triangular increments, including the determinant
correction in the diagonal coordinates. -/

@[expose] public noncomputable section

open Matrix Polynomial

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverPositiveGramLinear (X Y : M) : M :=
  (1 / 3 : ℂ) • (Y + Yᴴ - X - Xᴴ)

def crossoverPositiveGramQuadratic (X Y : M) : M :=
  (1 / 3 : ℂ) • (X ^ 2 + X * Xᴴ + Xᴴ ^ 2 + Y * Yᴴ)

def crossoverPositiveGramCubic (X : M) : M :=
  -(1 / 3 : ℂ) • (X ^ 3 + X ^ 2 * Xᴴ + X * Xᴴ ^ 2 + Xᴴ ^ 3)

def crossoverPositiveGramQuartic (X : M) : M :=
  (1 / 3 : ℂ) • (X ^ 4 + X ^ 3 * Xᴴ + X ^ 2 * Xᴴ ^ 2 + X * Xᴴ ^ 3 + Xᴴ ^ 4)

def crossoverPositiveNeumannPolynomial (X : M) : Polynomial M :=
  1 - monomial 1 X + monomial 2 (X ^ 2) -
    monomial 3 (X ^ 3) + monomial 4 (X ^ 4)

def crossoverPositiveGramDeviationSeries (X Y : M) : Polynomial M :=
  (1 / 3 : ℂ) • (crossoverPositiveNeumannPolynomial X * crossoverPositiveNeumannPolynomial Xᴴ +
    1 + (1 + monomial 1 Y) * (1 + monomial 1 Yᴴ)) - 1

set_option maxHeartbeats 15000000 in
theorem coeff_crossoverPositiveGramDeviationSeries (X Y : M) (n : ℕ) (hn : n ≤ 4) :
    (crossoverPositiveGramDeviationSeries X Y).coeff n =
      (crossoverQuarticDeviation (crossoverPositiveGramLinear X Y)
        (crossoverPositiveGramQuadratic X Y) (crossoverPositiveGramCubic X)
        (crossoverPositiveGramQuartic X)).coeff n := by
  interval_cases n <;>
    norm_num [crossoverPositiveGramDeviationSeries, crossoverPositiveNeumannPolynomial,
      crossoverQuarticDeviation, crossoverPositiveGramLinear, crossoverPositiveGramQuadratic,
      crossoverPositiveGramCubic, crossoverPositiveGramQuartic, add_mul, mul_add, sub_mul, mul_sub,
      Polynomial.coeff_monomial, Polynomial.monomial_mul_monomial, Polynomial.coeff_one,
      Polynomial.coeff_smul, Polynomial.coeff_add, Polynomial.coeff_sub] <;>
    module

private theorem coeff_pow_eq_of_coeff_eq {P Q : Polynomial M} {n : ℕ}
    (h : ∀ i ≤ n, P.coeff i = Q.coeff i) (d : ℕ) :
    ∀ i ≤ n, (P ^ d).coeff i = (Q ^ d).coeff i := by
  induction d with
  | zero => simp
  | succ d ih =>
    intro i hi
    rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp' := Finset.mem_antidiagonal.mp hp
    rw [ih p.1 (by omega), h p.2 (by omega)]

private theorem coeff_crossoverAngularTracePolynomial_congr (q : ℝ) {P Q : Polynomial M}
    {n : ℕ} (h : ∀ i ≤ n, P.coeff i = Q.coeff i) :
    (crossoverAngularTracePolynomial q P).coeff n = (crossoverAngularTracePolynomial q Q).coeff n := by
  simp only [crossoverAngularTracePolynomial, Polynomial.coeff_add, Polynomial.coeff_smul,
    h n le_rfl, coeff_pow_eq_of_coeff_eq h 2 n le_rfl, coeff_pow_eq_of_coeff_eq h 3 n le_rfl,
    coeff_pow_eq_of_coeff_eq h 4 n le_rfl]

def crossoverPositiveLocalTraceSeries (q : ℝ) (X Y : M) : Polynomial M :=
  crossoverAngularTracePolynomial q (crossoverPositiveGramDeviationSeries X Y) +
    (2 / 3 : ℂ) • (crossoverAngularTracePolynomial 0 (monomial 1 X) -
      crossoverAngularTracePolynomial 0 (monomial 1 Y))

private theorem angularTracePolynomial_one_monomial (X : M) :
    crossoverAngularTracePolynomial 0 (monomial 1 X) =
      crossoverAngularTracePolynomial 0 (crossoverQuarticDeviation X 0 0 0) := by
  simp [crossoverQuarticDeviation]

theorem trace_coeff_crossoverPositiveLocalTraceSeries_three (q : ℝ) (X Y : M) :
    ((crossoverPositiveLocalTraceSeries q X Y).coeff 3).trace =
      let B₁ := crossoverPositiveGramLinear X Y
      let B₂ := crossoverPositiveGramQuadratic X Y
      let B₃ := crossoverPositiveGramCubic X
      (1 - (q : ℂ)) * B₃.trace +
        2 * ((q : ℂ) - 1 / 2) * (B₁ * B₂).trace +
        (1 / 3 - (q : ℂ)) * (B₁ ^ 3).trace +
        (2 / 9 : ℂ) * ((X ^ 3).trace - (Y ^ 3).trace) := by
  dsimp only
  unfold crossoverPositiveLocalTraceSeries
  rw [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_sub,
    coeff_crossoverAngularTracePolynomial_congr q (fun i hi ↦
      coeff_crossoverPositiveGramDeviationSeries X Y i (by omega)),
    angularTracePolynomial_one_monomial X, angularTracePolynomial_one_monomial Y]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    trace_coeff_crossoverAngularTracePolynomial_three, Complex.ofReal_zero,
    Matrix.trace_zero, mul_zero]
  ring

theorem trace_coeff_crossoverPositiveLocalTraceSeries_four (q : ℝ) (X Y : M) :
    ((crossoverPositiveLocalTraceSeries q X Y).coeff 4).trace =
      let B₁ := crossoverPositiveGramLinear X Y
      let B₂ := crossoverPositiveGramQuadratic X Y
      let B₃ := crossoverPositiveGramCubic X
      let B₄ := crossoverPositiveGramQuartic X
      (1 - (q : ℂ)) * B₄.trace +
        ((q : ℂ) - 1 / 2) * (2 * (B₁ * B₃).trace + (B₂ ^ 2).trace) +
        3 * (1 / 3 - (q : ℂ)) * (B₁ ^ 2 * B₂).trace +
        ((q : ℂ) - 1 / 4) * (B₁ ^ 4).trace - ((X ^ 4).trace - (Y ^ 4).trace) / 6 := by
  dsimp only
  unfold crossoverPositiveLocalTraceSeries
  rw [Polynomial.coeff_add, Polynomial.coeff_smul, Polynomial.coeff_sub,
    coeff_crossoverAngularTracePolynomial_congr q (fun i hi ↦
      coeff_crossoverPositiveGramDeviationSeries X Y i (by omega)),
    angularTracePolynomial_one_monomial X, angularTracePolynomial_one_monomial Y]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
    trace_coeff_crossoverAngularTracePolynomial_four, Complex.ofReal_zero,
    Matrix.trace_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  ring

end NHBandPoisson
