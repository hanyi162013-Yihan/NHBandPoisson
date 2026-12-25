module

public import NHBandPoisson.GaussianFourthMoment
public import Mathlib.MeasureTheory.Integral.Pi

/-! The centered cubic Gaussian polynomials used to discard the
long coefficients of the scalar crossover filter. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory BigOperators ENNReal

namespace NHBandPoisson

private theorem crossoverStdGaussian_iteratedDeriv_recurrence (j : ℕ) :
    let f (t : ℝ) := Real.exp (t^2/2)
    iteratedDeriv (j+2) f 0 = (j+1:ℕ) * iteratedDeriv j f 0 := by
  intro f
  have hD : deriv f = fun t ↦ t*f t := by
    funext t
    have h := (((hasDerivAt_id t).pow 2).div_const 2).exp
    convert h.deriv using 1 <;> first | rfl | (simp [f]; ring)
  have hSmooth : ContDiff ℝ ⊤ f := by unfold f; fun_prop
  have hId : ContDiffAt ℝ (j+1) (fun t : ℝ ↦ t) 0 := contDiff_id.contDiffAt
  have hf : ContDiffAt ℝ (j+1) f 0 := (hSmooth.of_le le_top).contDiffAt
  rw [show j+2=(j+1)+1 by omega,iteratedDeriv_succ',hD,iteratedDeriv_fun_mul hId hf]
  rw [Finset.sum_eq_single 1]
  · simp only [Nat.choose_one_right,iteratedDeriv_fun_id_zero,ite_true,mul_one]
    rw [Nat.add_sub_cancel]
  · intro i _ hi
    simp [iteratedDeriv_fun_id_zero,hi]
  · intro h
    exact (h (Finset.mem_range.mpr (show 1 < j+1+1 by omega))).elim

theorem integral_pow_crossoverStdGaussian_recurrence (j : ℕ) :
    (∫ x : ℝ, x^(j+2) ∂gaussianReal 0 1) = (j+1:ℕ)*(∫ x : ℝ, x^j ∂gaussianReal 0 1) := by
  have h (n : ℕ) :
      iteratedDeriv n (fun t : ℝ ↦ Real.exp (t^2/2)) 0 = ∫ x : ℝ, x^n ∂gaussianReal 0 1 := by
    have h := iteratedDeriv_mgf_zero (X := fun x : ℝ ↦ x) (μ := gaussianReal 0 1) (by simp) n
    rw [mgf_fun_id_gaussianReal] at h
    simpa only [zero_mul,zero_add,NNReal.coe_one,one_mul,Pi.pow_apply] using h
  rw [← h,← h,crossoverStdGaussian_iteratedDeriv_recurrence]

theorem integral_six_crossoverStdGaussian :
    (∫ x : ℝ, x^6 ∂gaussianReal 0 1) = 15 := by
  rw [show (6:ℕ)=4+2 by decide,integral_pow_crossoverStdGaussian_recurrence,
    integral_four_gaussianReal_zero]
  norm_num

theorem integrable_pow_crossoverStdGaussian (j : ℕ) :
    Integrable (fun x : ℝ ↦ x^j) (gaussianReal 0 1) := by
  have hL : MemLp (id : ℝ → ℝ) (j:ℝ≥0∞) (gaussianReal 0 1) := by
    exact_mod_cast memLp_id_gaussianReal (j : ℝ≥0) (μ := 0) (v := 1)
  have h := hL.integrable_norm_pow' (p := j)
  apply (integrable_norm_iff ((measurable_id.pow_const j).aestronglyMeasurable)).mp
  simpa only [id_eq,norm_pow] using h

/-- Only the first four Hermite polynomials enter the scalar cubic. -/
def crossoverWickHermite (j : Fin 4) (x : ℝ) : ℝ :=
  if j=0 then 1 else if j=1 then x else if j=2 then x^2-1 else x^3-3*x

theorem integral_crossoverWickHermite_mul (i j : Fin 4) :
    (∫ x : ℝ, crossoverWickHermite i x*crossoverWickHermite j x ∂gaussianReal 0 1) =
      if i=j then (i.val.factorial:ℝ) else 0 := by
  let μ := gaussianReal 0 1
  have hPow (n : ℕ) : Integrable (fun x : ℝ ↦ x^n) μ :=
    integrable_pow_crossoverStdGaussian n
  have h₁ : (∫ x : ℝ, x ∂μ) = 0 := integral_id_gaussianReal
  have hNeg : (∫ x : ℝ, -x ∂μ) = 0 := by
    change (∫ x : ℝ, -(id x) ∂μ) = 0
    rw [integral_neg]
    change -(∫ x : ℝ, x ∂μ) = 0
    rw [h₁,neg_zero]
  have h₂ : (∫ x : ℝ, x^2 ∂μ) = 1 := by
    have h := integral_pow_crossoverStdGaussian_recurrence 0
    norm_num at h
    exact h
  have h₃ : (∫ x : ℝ, x^3 ∂μ) = 0 := by
    have h := integral_pow_crossoverStdGaussian_recurrence 1
    norm_num at h
    exact h
  have h₄ : (∫ x : ℝ, x^4 ∂μ) = 3 := by
    simpa using integral_four_gaussianReal_zero (1:ℝ≥0)
  have h₅ : (∫ x : ℝ, x^5 ∂μ) = 0 := by
    have h := integral_pow_crossoverStdGaussian_recurrence 3
    norm_num at h
    change (∫ x : ℝ, x^5 ∂μ) = 4*(∫ x : ℝ, x^3 ∂μ) at h
    rw [h,h₃,mul_zero]
  have h₆ : (∫ x : ℝ, x^6 ∂μ) = 15 := integral_six_crossoverStdGaussian
  have hId : Integrable (fun x : ℝ ↦ x) μ := by simpa only [pow_one] using hPow 1
  have hConst (a : ℝ) : (∫ _ : ℝ, a ∂μ) = a := by simp [μ]
  have hConstI (a : ℝ) : Integrable (fun _ : ℝ ↦ a) μ := integrable_const _
  have hMulPow (n : ℕ) (a : ℝ) : Integrable (fun x ↦ x^n*a) μ := (hPow n).mul_const _
  have hMulId (a : ℝ) : Integrable (fun x ↦ x*a) μ := hId.mul_const _
  change (∫ x, crossoverWickHermite i x*crossoverWickHermite j x ∂μ) = _
  fin_cases i <;> fin_cases j <;> norm_num [crossoverWickHermite]
  all_goals
    try conv_lhs =>
      arg 2
      intro x
      ring_nf
  all_goals
    simp (disch := solve_by_elim [hPow,hId,hConstI,hMulPow,hMulId,
      Integrable.add,Integrable.sub,Integrable.neg]) [
      h₁,h₂,h₃,h₄,h₅,h₆,hNeg,hConst,integral_add,integral_sub,integral_neg,integral_mul_const]
  all_goals norm_num

/-- Orthogonality factors over the independent innovations, including
when several occurrences in a cubic lie at the same coordinate. -/
theorem integral_crossoverWickHermite_prod_mul {I : Type*} [Fintype I] (r s : I → Fin 4) :
    (∫ x : I → ℝ, (∏ i, crossoverWickHermite (r i) (x i)) *
        (∏ i, crossoverWickHermite (s i) (x i)) ∂Measure.pi (fun _ ↦ gaussianReal 0 1)) =
      if r = s then ∏ i, ((r i).val.factorial:ℝ) else 0 := by
  classical
  have hProd := integral_fintype_prod_eq_prod (μ := fun _ : I ↦ gaussianReal 0 1)
    (fun i x ↦ crossoverWickHermite (r i) x*crossoverWickHermite (s i) x)
  simp only [Finset.prod_mul_distrib] at hProd
  rw [hProd]
  simp_rw [integral_crossoverWickHermite_mul]
  by_cases h : r = s
  · subst s
    simp
  · obtain ⟨i,hi⟩ : ∃ i, r i ≠ s i := by
      by_contra! hEq
      exact h (funext hEq)
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)



private def crossoverWickHermitePolynomial (j : Fin 4) : Polynomial ℝ :=
  if j=0 then 1 else if j=1 then Polynomial.X else
    if j=2 then Polynomial.X^2-1 else Polynomial.X^3-Polynomial.C 3*Polynomial.X

private theorem eval_crossoverWickHermitePolynomial (j : Fin 4) (x : ℝ) :
    (crossoverWickHermitePolynomial j).eval x = crossoverWickHermite j x := by
  fin_cases j <;> simp [crossoverWickHermitePolynomial,crossoverWickHermite]

theorem integrable_crossoverWickHermite_mul (i j : Fin 4) :
    Integrable (fun x : ℝ ↦ crossoverWickHermite i x*crossoverWickHermite j x) (gaussianReal 0 1) := by
  have h (p : Polynomial ℝ) : Integrable (fun x : ℝ ↦ p.eval x) (gaussianReal 0 1) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      have he : (fun x : ℝ ↦ (p+q).eval x) = (fun x : ℝ ↦ p.eval x)+(fun x : ℝ ↦ q.eval x) := by
        funext x
        exact Polynomial.eval_add
      rw [he]
      exact hp.add hq
    | monomial n c =>
      simpa only [Polynomial.eval_monomial] using (integrable_pow_crossoverStdGaussian n).const_mul c
  simpa only [Polynomial.eval_mul,eval_crossoverWickHermitePolynomial] using
    h (crossoverWickHermitePolynomial i*crossoverWickHermitePolynomial j)

end NHBandPoisson
