module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-! The fourth moment of a centered Gaussian is three times
the square of its variance. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory NNReal ENNReal

namespace NHBandPoisson

private theorem iteratedDeriv_four_exp_quadratic (v : ℝ) :
    iteratedDeriv 4 (fun t : ℝ ↦ Real.exp (v*t^2/2)) 0 = 3*v^2 := by
  let E (t : ℝ) := Real.exp (v*t^2/2)
  have hD (t : ℝ) : HasDerivAt E (v*t*E t) t := by
    have h := ((((hasDerivAt_id t).pow 2).const_mul v).div_const 2).exp
    convert h using 1 <;> first | rfl | (simp [E] <;> ring)
  have hD₁ : deriv E = fun t ↦ v*t*E t := funext fun t ↦ (hD t).deriv
  have hD₂ : deriv (fun t ↦ v*t*E t) = fun t ↦ (v+v^2*t^2)*E t := by
    funext t
    have h := ((hasDerivAt_id t).const_mul v).mul (hD t)
    convert h.deriv using 1 <;> first | rfl | (simp [E] <;> ring)
  have hD₃ : deriv (fun t ↦ (v+v^2*t^2)*E t) = fun t ↦ (3*v^2*t+v^3*t^3)*E t := by
    funext t
    have h := ((hasDerivAt_const t v).add (((hasDerivAt_id t).pow 2).const_mul (v^2))).mul (hD t)
    convert h.deriv using 1 <;> first | rfl | (simp [E] <;> ring)
  have hD₄ : deriv (fun t ↦ (3*v^2*t+v^3*t^3)*E t) 0 = 3*v^2 := by
    have h := (((hasDerivAt_id (0:ℝ)).const_mul (3*v^2)).add
      (((hasDerivAt_id (0:ℝ)).pow 3).const_mul (v^3))).mul (hD 0)
    convert h.deriv using 1 <;> first | rfl | norm_num [E]
  change iteratedDeriv 4 E 0 = _
  rw [iteratedDeriv_succ (n:=3),iteratedDeriv_succ (n:=2),
    iteratedDeriv_succ (n:=1),iteratedDeriv_one,hD₁,hD₂,hD₃,hD₄]

theorem integral_four_gaussianReal_zero (v : ℝ≥0) :
    (∫ x, x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  have h := iteratedDeriv_mgf_zero (X:=fun x : ℝ ↦ x) (μ:=gaussianReal 0 v) (by simp) 4
  change iteratedDeriv 4 (mgf (fun x : ℝ ↦ x) (gaussianReal 0 v)) 0 =
    (∫ x, x^4 ∂gaussianReal 0 v) at h
  rw [← h,mgf_fun_id_gaussianReal]
  simp only [zero_mul,zero_add]
  exact iteratedDeriv_four_exp_quadratic _

theorem integrable_four_of_hasGaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X μ) :
    Integrable (fun x ↦ (X x)^4) μ := by
  have hL : MemLp X (4:ℝ≥0∞) μ := hX.memLp (by simp)
  have h := hL.integrable_norm_pow (p:=4) (by decide)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  change ‖X x‖^4 = (X x)^4
  rw [Real.norm_eq_abs,show (4:ℕ) = 2*2 from rfl,pow_mul,pow_mul,sq_abs]

theorem integral_four_of_hasGaussianLaw_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : HasGaussianLaw X μ) (hM : (∫ x, X x ∂μ) = 0) :
    (∫ x, (X x)^4 ∂μ) = 3*(variance X μ)^2 := by
  have hE : Measurable (fun x : ℝ ↦ x^4) := measurable_id.pow_const _
  rw [← integral_map hX.aemeasurable hE.aestronglyMeasurable,hX.map_eq_gaussianReal,hM,
    integral_four_gaussianReal_zero,Real.coe_toNNReal _ (variance_nonneg _ _)]

end NHBandPoisson
