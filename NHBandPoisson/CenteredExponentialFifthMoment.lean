module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Uniform two-sided exponential bounds control the fifth absolute moment
at the natural scale of the centered variable. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem abs_log_one_sub_add_le_two_sq {x : ℝ} (h : |x| ≤ 1/2) :
    |Real.log (1-x)+x| ≤ 2*x^2 := by
  have hh := Real.abs_log_sub_add_sum_range_le (h.trans_lt (by norm_num)) 1
  simp only [Finset.sum_range_one,Nat.zero_add,pow_one,Nat.cast_zero,zero_add,div_one,Nat.reduceAdd,sq_abs] at hh
  rw [add_comm] at hh
  refine hh.trans ?_
  apply (div_le_iff₀ (by linarith)).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h)]

theorem integrable_and_abs_fifth_le_of_exp_bounds {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) {s B : ℝ}
    (hs : 0 < s) (hB : 0 ≤ B)
    (hP : (∫⁻ ω, ENNReal.ofReal (Real.exp (X ω/s)) ∂μ) ≤ ENNReal.ofReal B)
    (hM : (∫⁻ ω, ENNReal.ofReal (Real.exp (-(X ω/s))) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable (fun ω ↦ |X ω|^5) μ ∧
      (∫ ω, |X ω|^5 ∂μ) ≤ (240*B)*s^5 := by
  let f (ω : Ω) := |X ω|^5
  let p (ω : Ω) := Real.exp (X ω/s)
  let q (ω : Ω) := Real.exp (-(X ω/s))
  have hExp (ω : Ω) : Real.exp (|X ω|/s) ≤ p ω+q ω := by
    rcases le_or_gt 0 (X ω) with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_nonpos h.le,neg_div]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hF (ω : Ω) : f ω ≤ (120*s^5)*(p ω+q ω) := by
    have h := Real.pow_div_factorial_le_exp (|X ω|/s) (by positivity) 5
    norm_num at h
    rw [div_pow,div_div] at h
    have hmul := (div_le_iff₀ (show 0 < s^5*120 by positivity)).mp (h.trans (hExp ω))
    unfold f
    linarith
  have hp : Measurable p := Real.continuous_exp.measurable.comp (hX.div_const _)
  have hq : Measurable q := Real.continuous_exp.measurable.comp (hX.div_const _).neg
  have hf : Measurable f := (continuous_abs.measurable.comp hX).pow_const _
  have hF' : (∫⁻ ω, ENNReal.ofReal (f ω) ∂μ) ≤ ENNReal.ofReal ((240*B)*s^5) := by
    calc
      _ ≤ ∫⁻ ω, ENNReal.ofReal ((120*s^5)*(p ω+q ω)) ∂μ :=
        lintegral_mono fun ω ↦ ENNReal.ofReal_le_ofReal (hF ω)
      _ = ENNReal.ofReal (120*s^5) *
          ((∫⁻ ω, ENNReal.ofReal (p ω) ∂μ)+(∫⁻ ω, ENNReal.ofReal (q ω) ∂μ)) := by
        have he (ω : Ω) : ENNReal.ofReal ((120*s^5)*(p ω+q ω)) =
            ENNReal.ofReal (120*s^5)*(ENNReal.ofReal (p ω)+ENNReal.ofReal (q ω)) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          unfold p q
          rw [ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
        simp_rw [he]
        have hSum : Measurable (fun ω ↦ ENNReal.ofReal (p ω)+ENNReal.ofReal (q ω)) :=
          hp.ennreal_ofReal.add hq.ennreal_ofReal
        rw [lintegral_const_mul _ hSum,lintegral_add_left hp.ennreal_ofReal]
      _ ≤ ENNReal.ofReal (120*s^5)*(ENNReal.ofReal B+ENNReal.ofReal B) :=
        by gcongr <;> assumption
      _ = _ := by
        rw [← ENNReal.ofReal_add hB hB,← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
  have hf₀ : ∀ᵐ ω ∂μ, 0 ≤ f ω := ae_of_all _ fun ω ↦ pow_nonneg (abs_nonneg _) _
  refine ⟨⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hf₀).mpr
    (hF'.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hf₀ hf.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hF').trans_eq (ENNReal.toReal_ofReal (by positivity))

end NHBandPoisson
