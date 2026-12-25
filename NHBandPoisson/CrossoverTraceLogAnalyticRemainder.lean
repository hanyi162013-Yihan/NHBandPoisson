module

public import NHBandPoisson.CrossoverPositiveGramRemainder

/-! The trace polynomial approximates the actual log determinant and
inverse trace along a matrix path with a fifth-order deviation error. -/

@[expose] public noncomputable section

open Filter Matrix Polynomial Asymptotics
open scoped Matrix.Norms.Elementwise Topology

namespace NHBandPoisson

variable {k : ℕ}
local notation "M" => Matrix (Fin k) (Fin k) ℂ

def crossoverComplexDeviationAction (q : ℝ) (E : M) : ℂ :=
  Complex.log (1 + E).det + (q : ℂ) * ((1 + E)⁻¹ - 1).trace

theorem isBigO_crossoverTrace_of_matrix {α : Type*} {l : Filter α} {D : α → M}
    {g : α → ℂ} (hD : D =O[l] g) :
    (fun x ↦ (D x).trace) =O[l] g := by
  obtain ⟨c, h⟩ := hD.isBigOWith
  refine IsBigO.of_bound ((k : ℝ) * c) ?_
  filter_upwards [h.bound] with x hx
  exact (norm_trace_le_card_mul_entrywise_norm _).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k))

private theorem isBigO_matrix_pow_sub {A B : ℝ → M} {g : ℝ → ℂ}
    (hA : A =O[𝓝 0] (fun _ ↦ (1 : ℂ))) (hB : B =O[𝓝 0] (fun _ ↦ (1 : ℂ)))
    (hD : (fun t ↦ A t - B t) =O[𝓝 0] g) (n : ℕ) :
    (fun t ↦ A t ^ n - B t ^ n) =O[𝓝 0] g := by
  have hBP (m : ℕ) : (fun t ↦ B t ^ m) =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℂ)) := by
    induction m with
    | zero => simpa only [pow_zero] using
        (isBigO_const_one ℂ (1 : M) (𝓝 (0 : ℝ)) :
          (fun _ ↦ (1 : M)) =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℂ)))
    | succ m hm =>
      simpa only [pow_succ, mul_one] using isBigO_matrix_mul_entrywise hm hB
  induction n with
  | zero => simpa only [pow_zero, sub_self] using
      (isBigO_zero g (𝓝 (0 : ℝ)) : (fun _ ↦ (0 : M)) =O[𝓝 (0 : ℝ)] g)
  | succ n ih =>
    have h₁ := (isBigO_matrix_mul_entrywise ih hA).congr_right (fun _ ↦ mul_one _)
    have h₂ := (isBigO_matrix_mul_entrywise (hBP n) hD).congr_right (fun _ ↦ one_mul _)
    refine (h₁.add h₂).congr_left fun t ↦ ?_
    rw [pow_succ, pow_succ]
    noncomm_ring

private theorem isBigO_trace_pow_sub {A B : ℝ → M} {g : ℝ → ℂ}
    (hA : A =O[𝓝 0] (fun _ ↦ (1 : ℂ))) (hB : B =O[𝓝 0] (fun _ ↦ (1 : ℂ)))
    (hD : (fun t ↦ A t - B t) =O[𝓝 0] g) (n : ℕ) :
    (fun t ↦ (A t ^ n).trace - (B t ^ n).trace) =O[𝓝 0] g := by
  simpa only [Matrix.trace_sub] using isBigO_crossoverTrace_of_matrix
    (isBigO_matrix_pow_sub hA hB hD n)

theorem trace_crossoverAngularTracePolynomial_eval (q : ℝ) (P : Polynomial M) (z : ℂ) :
    (crossoverMatrixPolynomialEval z (crossoverAngularTracePolynomial q P)).trace =
      ginibreAngularLogQuarticInDeviation q (crossoverMatrixPolynomialEval z P) := by
  simp only [crossoverAngularTracePolynomial, ginibreAngularLogQuarticInDeviation,
    ginibreAngularLogCubicInDeviation, map_add, map_pow, map_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

private theorem isBigO_crossoverDeviationAction_sub_quartic
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {E : ℝ → M}
    (hE : E =O[𝓝 0] (fun t ↦ (t : ℂ))) :
    (fun t ↦ crossoverComplexDeviationAction q (E t) -
      ginibreAngularLogQuarticInDeviation q (E t)) =O[𝓝 0] (fun t ↦ (t : ℂ) ^ 5) := by
  obtain ⟨δ, hδ, hNear⟩ := exists_norm_ginibreAngularLog_sub_quarticInDeviation_le (k := k)
  have hZero : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto
  have hNorm : Tendsto (fun t ↦ ‖E t‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero] using (hE.trans_tendsto hZero).norm
  have hNearE := hNorm.eventually_le_const hδ
  obtain ⟨c, hc, hC⟩ := hE.exists_pos
  refine IsBigO.of_bound (4 * (k : ℝ) ^ 6 * c ^ 5) ?_
  filter_upwards [hNearE, hC.bound] with t ht hBound
  calc
    _ ≤ 4 * (k : ℝ) ^ 6 * ‖E t‖ ^ 5 := hNear (E t) (by simpa using ht) q hq hq'
    _ ≤ 4 * (k : ℝ) ^ 6 * (c * ‖(t : ℂ)‖) ^ 5 := by gcongr
    _ = _ := by rw [norm_pow, mul_pow]; ring

theorem isBigO_crossoverDeviationAction_sub_tracePolynomial
    {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) {E : ℝ → M}
    (P : Polynomial M) (hE : E =O[𝓝 0] (fun t ↦ (t : ℂ)))
    (hClose : (fun t ↦ E t - crossoverMatrixPolynomialEval (t : ℂ) P) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5)) :
    (fun t ↦ crossoverComplexDeviationAction q (E t) -
      (crossoverMatrixPolynomialEval (t : ℂ) (crossoverAngularTracePolynomial q P)).trace) =O[𝓝 0]
      (fun t ↦ (t : ℂ) ^ 5) := by
  let A (t : ℝ) := crossoverMatrixPolynomialEval (t : ℂ) P
  have hE' : E =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℂ)) :=
    hE.trans Complex.continuous_ofReal.continuousAt.isBigO
  have hA : A =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℂ)) :=
    ((continuous_crossoverMatrixPolynomialEval P).comp Complex.continuous_ofReal).continuousAt.isBigO
  have h₁ := (isBigO_crossoverTrace_of_matrix hClose).const_mul_left (1 - (q : ℂ))
  simp only [Matrix.trace_sub] at h₁
  have h₂ := (isBigO_trace_pow_sub hE' hA hClose 2).const_mul_left ((q : ℂ) - 1 / 2)
  have h₃ := (isBigO_trace_pow_sub hE' hA hClose 3).const_mul_left (1 / 3 - (q : ℂ))
  have h₄ := (isBigO_trace_pow_sub hE' hA hClose 4).const_mul_left ((q : ℂ) - 1 / 4)
  refine (isBigO_crossoverDeviationAction_sub_quartic hq hq' hE).triangle
    ((((h₁.add h₂).add h₃).add h₄).congr_left fun t ↦ ?_)
  rw [trace_crossoverAngularTracePolynomial_eval]
  unfold ginibreAngularLogQuarticInDeviation ginibreAngularLogCubicInDeviation A
  ring

end NHBandPoisson
