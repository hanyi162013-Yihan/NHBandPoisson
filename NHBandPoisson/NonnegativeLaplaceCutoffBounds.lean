module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! A change in a Laplace parameter bounds the integral over a
threshold event by a constant times the full transform. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set

namespace NHBandPoisson

def realProbabilityLaplace (P : ProbabilityMeasure ℝ) (u : ℝ) : ℝ :=
  ∫ x, Real.exp (-u*x) ∂(P : Measure ℝ)

theorem integrable_exp_neg_mul_probability_of_nonnegative (P : ProbabilityMeasure ℝ)
    (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) {u : ℝ} (hu : 0 ≤ u) :
    Integrable (fun x ↦ Real.exp (-u*x)) (P : Measure ℝ) := by
  refine Integrable.of_bound
    (Real.continuous_exp.measurable.comp (measurable_id.const_mul (-u))).aestronglyMeasurable
    1 ?_
  filter_upwards [hP] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu) hx)

theorem realProbabilityLaplace_pos (P : ProbabilityMeasure ℝ)
    (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) {u : ℝ} (hu : 0 ≤ u) :
    0 < realProbabilityLaplace P u :=
  integral_exp_pos (integrable_exp_neg_mul_probability_of_nonnegative P hP hu)

theorem setIntegral_laplace_le_rescaled_laplace (P : ProbabilityMeasure ℝ)
    (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x)
    {S : Set ℝ} (hS : MeasurableSet S) {u v a : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hPoint : ∀ x ∈ S, -u*x ≤ a-v*x) :
    (∫ x in S, Real.exp (-u*x) ∂(P : Measure ℝ)) ≤ Real.exp a*realProbabilityLaplace P v := by
  have hU := integrable_exp_neg_mul_probability_of_nonnegative P hP hu
  have hV := (integrable_exp_neg_mul_probability_of_nonnegative P hP hv).const_mul (Real.exp a)
  calc
    _ ≤ ∫ x in S, Real.exp a*Real.exp (-v*x) ∂(P : Measure ℝ) := by
      refine setIntegral_mono_on hU.integrableOn hV.integrableOn hS fun x hx ↦ ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [hPoint x hx])
    _ ≤ ∫ x, Real.exp a*Real.exp (-v*x) ∂(P : Measure ℝ) :=
      setIntegral_le_integral hV (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = _ := by rw [integral_const_mul]; rfl

theorem measureReal_Iic_le_exp_mul_probabilityLaplace (P : ProbabilityMeasure ℝ)
    (hP : ∀ᵐ x ∂(P : Measure ℝ), 0 ≤ x) {u : ℝ} (hu : 0 ≤ u) (t : ℝ) :
    (P : Measure ℝ).real (Iic t) ≤ Real.exp (u*t)*realProbabilityLaplace P u := by
  let μ := (P : Measure ℝ)
  have hI := integrable_exp_neg_mul_probability_of_nonnegative P hP hu
  have hL : Real.exp (-(u*t))*μ.real (Iic t) ≤ realProbabilityLaplace P u := by
    calc
      _ = ∫ _x in Iic t, Real.exp (-(u*t)) ∂μ := by rw [setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ ∫ x in Iic t, Real.exp (-u*x) ∂μ := by
        refine setIntegral_mono_on (integrable_const _).integrableOn hI.integrableOn measurableSet_Iic fun x hx ↦ ?_
        apply Real.exp_le_exp.mpr
        rw [← neg_mul]
        exact mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr hu)
      _ ≤ _ := setIntegral_le_integral hI (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have h := mul_le_mul_of_nonneg_left hL (Real.exp_pos (u*t)).le
  rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at h
  exact h

end NHBandPoisson
