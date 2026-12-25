module

public import NHBandPoisson.CrossoverTraceLogAnalyticRemainder

/-! The positive local likelihood along adjacent affine increments
equals the trace-series expansion through degree four. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Asymptotics
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverPositiveAffineLocalAction (q : ℝ) (X Y : M) (t : ℝ) : ℂ :=
  crossoverComplexDeviationAction q (crossoverPositiveAffineGramDeviation X Y t) +
    (2 / 3 : ℂ) * (Complex.log (crossoverMatrixAffine X t).det -
      Complex.log (crossoverMatrixAffine Y t).det)

theorem isBigO_crossoverParameter_fifth_le_linear :
    (fun t : ℝ ↦ (t : ℂ) ^ 5) =O[𝓝 0] (fun t ↦ (t : ℂ)) := by
  have hT : Tendsto (fun t : ℝ ↦ ‖(t : ℂ)‖) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, norm_zero] using
      (Complex.continuous_ofReal.norm.continuousAt (x := (0 : ℝ))).tendsto
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)] with t ht
  rw [norm_pow, one_mul, show (5 : ℕ) = 4 + 1 by decide, pow_succ]
  exact mul_le_of_le_one_left (norm_nonneg _) (by
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg (t : ℂ)) ht 4)

theorem isBigO_crossoverPositiveAffineGramDeviation (X Y : M) :
    crossoverPositiveAffineGramDeviation X Y =O[𝓝 (0 : ℝ)] (fun t ↦ (t : ℂ)) := by
  let P := crossoverPositiveGramDeviationSeries X Y
  have hP : (fun t : ℝ ↦ crossoverMatrixPolynomialEval (t : ℂ) P) =O[𝓝 0]
      (fun t ↦ (t : ℂ)) := by
    have hCoeff (i : ℕ) (hi : i < 1) : P.coeff i = 0 := by
      have h : i = 0 := by omega
      subst i
      rw [show P = crossoverPositiveGramDeviationSeries X Y by rfl,
        coeff_crossoverPositiveGramDeviationSeries X Y 0 (by decide)]
      simp [crossoverQuarticDeviation, Polynomial.coeff_monomial]
    simpa only [pow_one] using isBigO_crossoverMatrixPolynomialEval_of_coeff_zero P 1 hCoeff
  have hD := (isBigO_crossoverPositiveAffineGramDeviation_sub_series X Y).trans
    isBigO_crossoverParameter_fifth_le_linear
  exact (hD.congr_of_sub).2 hP

private theorem isBigO_affineLogDet_sub_tracePolynomial (X : M) :
    (fun t : ℝ ↦ Complex.log (crossoverMatrixAffine X t).det -
      (crossoverMatrixPolynomialEval (t : ℂ)
        (crossoverAngularTracePolynomial 0 (monomial 1 X))).trace) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5) := by
  have hE : (fun t : ℝ ↦ (t : ℂ) • X) =O[𝓝 0] (fun t ↦ (t : ℂ)) := by
    refine IsBigO.of_bound ‖X‖ (Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, mul_comm]
  have hExact : (fun t : ℝ ↦ (t : ℂ) • X -
      crossoverMatrixPolynomialEval (t : ℂ) (monomial 1 X)) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5) := by
    simp only [crossoverMatrixPolynomialEval_monomial, pow_one, sub_self]
    exact isBigO_zero _ _
  simpa only [crossoverComplexDeviationAction, crossoverMatrixAffine, Complex.ofReal_zero,
    zero_mul, add_zero] using isBigO_crossoverDeviationAction_sub_tracePolynomial
      (q := 0) le_rfl (by norm_num) (monomial 1 X) hE hExact

theorem isBigO_crossoverPositiveAffineLocalAction_sub_traceSeries {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (X Y : M) :
    (fun t : ℝ ↦ crossoverPositiveAffineLocalAction q X Y t -
      (crossoverMatrixPolynomialEval (t : ℂ) (crossoverPositiveLocalTraceSeries q X Y)).trace) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5) := by
  have hGram := isBigO_crossoverDeviationAction_sub_tracePolynomial hq hq'
    (crossoverPositiveGramDeviationSeries X Y) (isBigO_crossoverPositiveAffineGramDeviation X Y)
    (isBigO_crossoverPositiveAffineGramDeviation_sub_series X Y)
  have hDet := ((isBigO_affineLogDet_sub_tracePolynomial X).sub
    (isBigO_affineLogDet_sub_tracePolynomial Y)).const_mul_left (2 / 3 : ℂ)
  refine (hGram.add hDet).congr_left fun t ↦ ?_
  simp only [crossoverPositiveAffineLocalAction, crossoverPositiveLocalTraceSeries, map_add,
    map_sub, map_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  ring

theorem isBigO_crossoverTracePolynomialEval_sub_initial_terms
    (P : Polynomial M) (n : ℕ) :
    (fun t : ℝ ↦ (crossoverMatrixPolynomialEval (t : ℂ) P).trace -
      ∑ j ∈ Finset.range n, (t : ℂ) ^ j * (P.coeff j).trace) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ n) := by
  let Q := ∑ j ∈ Finset.range n, monomial j (P.coeff j)
  have hCoeff (i : ℕ) (hi : i < n) : P.coeff i = Q.coeff i := by
    unfold Q
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Polynomial.coeff_monomial, hji]
    · intro h
      exact (h (Finset.mem_range.mpr hi)).elim
  have h := isBigO_crossoverTrace_of_matrix
    (isBigO_crossoverMatrixPolynomialEval_sub_of_coeff_eq P Q n hCoeff)
  simpa only [Matrix.trace_sub, Q, map_sum, crossoverMatrixPolynomialEval_monomial,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul] using h

theorem isBigO_crossoverPositiveAffineLocalAction_sub_degree_four {q : ℝ}
    (hq : 0 ≤ q) (hq' : q ≤ 1) (X Y : M) :
    (fun t : ℝ ↦ crossoverPositiveAffineLocalAction q X Y t -
      ∑ j ∈ Finset.range 5, (t : ℂ) ^ j * ((crossoverPositiveLocalTraceSeries q X Y).coeff j).trace)
      =O[𝓝 0] (fun t ↦ (t : ℂ) ^ 5) :=
  (isBigO_crossoverPositiveAffineLocalAction_sub_traceSeries hq hq' X Y).triangle
    (isBigO_crossoverTracePolynomialEval_sub_initial_terms _ 5)

end NHBandPoisson
