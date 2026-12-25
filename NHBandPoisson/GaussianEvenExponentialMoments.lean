module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The first and second moments of the centered hyperbolic cosine. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace NHBandPoisson

theorem gaussianReal_cosh_sub_one_moments (v : ℝ≥0) (t : ℝ) :
    let μ := gaussianReal 0 v
    let A := (v : ℝ) * t ^ 2 / 2
    let C (x : ℝ) := Real.cosh (t * x) - 1
    Integrable C μ ∧ Integrable (fun x ↦ C x ^ 2) μ ∧
      (∫ x, C x ∂μ) = Real.exp A - 1 ∧
      (∫ x, C x ^ 2 ∂μ) = (Real.exp A - 1) ^ 2 * ((Real.exp A) ^ 2 + 2 * Real.exp A + 3) / 2 := by
  intro μ A C
  have hExp (u : ℝ) : (∫ x, Real.exp (u * x) ∂μ) = Real.exp ((v : ℝ) * u ^ 2 / 2) := by
    change mgf id (gaussianReal 0 v) u = _
    simp only [mgf_id_gaussianReal, zero_mul, zero_add]
  have hD (u : ℝ) : Integrable (fun x ↦ Real.cosh (u * x)) μ ∧
      (∫ x, Real.cosh (u * x) ∂μ) = Real.exp ((v : ℝ) * u ^ 2 / 2) := by
    simp_rw [Real.cosh_eq, ← neg_mul]
    have hP : Integrable (fun x ↦ Real.exp (u * x)) μ := integrable_exp_mul_gaussianReal u
    have hN : Integrable (fun x ↦ Real.exp (-u * x)) μ := integrable_exp_mul_gaussianReal (-u)
    refine ⟨(hP.add hN).div_const _, ?_⟩
    rw [integral_div, integral_add hP hN, hExp, hExp, neg_sq, add_div]
    ring
  have hConst (c : ℝ) : (∫ _ : ℝ, c ∂μ) = c := by simp [μ]
  have hI : Integrable C μ := (hD t).1.sub (integrable_const _)
  have h₁ : (∫ x, C x ∂μ) = Real.exp A - 1 := by
    unfold C
    rw [integral_sub (hD t).1 (integrable_const _), (hD t).2, hConst]
  have hSq (x : ℝ) : C x ^ 2 = Real.cosh ((2 * t) * x) / 2 - 2 * Real.cosh (t * x) + 3 / 2 := by
    rw [mul_assoc, Real.cosh_two_mul]
    unfold C
    nlinarith only [Real.cosh_sq_sub_sinh_sq (t * x)]
  have hFirst : Integrable (fun x ↦ Real.cosh ((2 * t) * x) / 2) μ := (hD (2 * t)).1.div_const 2
  have hSecond : Integrable (fun x ↦ 2 * Real.cosh (t * x)) μ := (hD t).1.const_mul 2
  refine ⟨hI, ?_, h₁, ?_⟩
  · simp_rw [hSq]
    exact (hFirst.sub hSecond).add (integrable_const _)
  · simp_rw [hSq]
    rw [integral_add (show Integrable (fun x ↦ Real.cosh ((2 * t) * x) / 2 - 2 * Real.cosh (t * x)) μ from
      hFirst.sub hSecond) (integrable_const _), integral_sub hFirst hSecond,
      integral_div, integral_const_mul, (hD (2 * t)).2, (hD t).2, hConst]
    change Real.exp ((v : ℝ) * (2 * t) ^ 2 / 2) / 2 - 2 * Real.exp A + 3 / 2 = _
    rw [show (v : ℝ) * (2 * t) ^ 2 / 2 = (4 : ℕ) * A by unfold A; ring, Real.exp_nat_mul]
    ring

end NHBandPoisson
