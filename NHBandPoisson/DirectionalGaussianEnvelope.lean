module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! A symmetric second-difference bound gives a Gaussian lower bound on line mass. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

/-- The density at the center of a line is bounded by the line mass times
the inverse Gaussian integral. The symmetric bound avoids differentiating
the log-density itself. -/
theorem density_le_lintegral_of_symmetric_quadratic (U : ℝ → ℝ) (hU : Measurable U)
    {K : ℝ} (hK : 0 < K) (hquad : ∀ t, U t + U (-t) ≤ 2 * U 0 + K * t ^ 2) :
    ENNReal.ofReal (Real.exp (-U 0)) ≤
      (ENNReal.ofReal (Real.sqrt (Real.pi / (K / 2))))⁻¹ *
        ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-U t)) := by
  let ρ (t : ℝ) := ENNReal.ofReal (Real.exp (-U t))
  let g (t : ℝ) := Real.exp (-(K / 2) * t ^ 2)
  let G := Real.sqrt (Real.pi / (K / 2))
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hU.neg)
  have hg : Continuous g := by unfold g; fun_prop
  have hG : 0 < G := Real.sqrt_pos.mpr (div_pos Real.pi_pos (by positivity))
  have hgval : (∫⁻ t : ℝ, ENNReal.ofReal (g t)) = ENNReal.ofReal G := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq (by positivity : 0 < K / 2))
      (ae_of_all _ (fun _ ↦ (Real.exp_pos _).le)), integral_gaussian]
  have hsym (t : ℝ) : ENNReal.ofReal (2 * Real.exp (-U 0)) * ENNReal.ofReal (g t) ≤ ρ t + ρ (-t) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    unfold ρ
    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    let a := Real.exp (-U t)
    let b := Real.exp (-U (-t))
    let c := Real.exp (-U 0) * g t
    have hab : c ^ 2 ≤ a * b := by
      unfold a b c g
      rw [pow_two, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [hquad t]
    have hc : 0 ≤ 2 * c := by unfold c g; positivity
    have hsum : 0 ≤ a + b := by unfold a b; positivity
    change 2 * Real.exp (-U 0) * g t ≤ a + b
    rw [mul_assoc]
    exact (sq_le_sq₀ hc hsum).mp (by nlinarith only [hab, sq_nonneg (a - b)])
  have hreflect : (∫⁻ t : ℝ, ρ (-t)) = ∫⁻ t : ℝ, ρ t :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp hρ
  have hline : ENNReal.ofReal (2 * Real.exp (-U 0)) * ENNReal.ofReal G ≤ 2 * ∫⁻ t : ℝ, ρ t := by
    have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (g t)) :=
      ENNReal.measurable_ofReal.comp hg.measurable
    rw [← hgval, ← lintegral_const_mul _ hm]
    calc
      _ ≤ ∫⁻ t : ℝ, ρ t + ρ (-t) := lintegral_mono hsym
      _ = _ := by
        rw [lintegral_add_left hρ, hreflect, two_mul]
  have hm : ρ 0 * ENNReal.ofReal G ≤ ∫⁻ t : ℝ, ρ t := by
    have hc : ENNReal.ofReal (2 * Real.exp (-U 0)) = 2 * ρ 0 := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [hc, mul_assoc] at hline
    exact (ENNReal.mul_le_mul_iff_left (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
      (by simpa only [mul_comm (2 : ℝ≥0∞)] using hline)
  have hg₀ : ENNReal.ofReal G ≠ 0 := (ENNReal.ofReal_pos.mpr hG).ne'
  have hfin : ENNReal.ofReal G ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp := mul_le_mul_of_nonneg_left hm (show 0 ≤ (ENNReal.ofReal G)⁻¹ from zero_le)
  change ρ 0 ≤ (ENNReal.ofReal G)⁻¹ * ∫⁻ t : ℝ, ρ t
  rwa [mul_comm (ρ 0), ← mul_assoc, ENNReal.inv_mul_cancel hg₀ hfin, one_mul] at hp

end NHBandPoisson
