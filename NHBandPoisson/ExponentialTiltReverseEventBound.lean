module

public import NHBandPoisson.ExponentialTiltEventBound

/-! Centered exponential moments of both signs also transfer small-event
bounds from the tilted law back to its reference law. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

private theorem integral_exp_le_of_secondMoment {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {M K : ℝ} (hM : ∀ x, |f x| ≤ M) (hK : 1 ≤ K)
    (h : (∫ x, Real.exp (2 * f x) ∂μ) ≤ K) :
    (∫ x, Real.exp (f x) ∂μ) ≤ K := by
  have hi : Integrable (fun x ↦ Real.exp (f x)) μ := integrable_exp_of_measurable_abs_le hf hM
  have hi₂ : Integrable (fun x ↦ Real.exp (2 * f x)) μ :=
    integrable_exp_of_measurable_abs_le (M := 2 * M) (hf.const_mul (2 : ℝ)) fun x ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hM x) (by norm_num)
  have hPoint (x : X) : Real.exp (f x) ≤ (Real.exp (2 * f x) + 1) / 2 := by
    rw [two_mul, Real.exp_add]
    nlinarith only [sq_nonneg (Real.exp (f x) - 1)]
  have hI := integral_mono hi ((hi₂.add (integrable_const 1)).div_const 2) hPoint
  change (∫ x, Real.exp (f x) ∂μ) ≤ (∫ x, (Real.exp (2 * f x) + 1) / 2 ∂μ) at hI
  rw [integral_div, integral_add hi₂ (integrable_const 1), integral_const, probReal_univ, one_smul] at hI
  linarith only [hI, h, hK]

theorem measureReal_le_sqrt_tilted_of_centered_exp_secondMoments {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Measurable f)
    {M K : ℝ} (hM : ∀ x, |f x| ≤ M) (hK : 1 ≤ K)
    (hPos : (∫ x, Real.exp (2 * (f x - ∫ y, f y ∂μ)) ∂μ) ≤ K)
    (hNeg : (∫ x, Real.exp ((-2) * (f x - ∫ y, f y ∂μ)) ∂μ) ≤ K)
    {A : Set X} (hA : MeasurableSet A) :
    μ.real A ≤ K * Real.sqrt ((μ.tilted f).real A) := by
  let m := ∫ y, f y ∂μ
  let F (x : X) := f x - m
  let Z := ∫ x, Real.exp (F x) ∂μ
  let d (x : X) := Real.exp (F x) / Z
  let a (x : X) := A.indicator (fun y ↦ Real.sqrt (d y)) x
  let b (x : X) := Real.sqrt ((d x)⁻¹)
  have hF : Measurable F := hf.sub_const m
  have hFB (x : X) : |F x| ≤ M + |m| := (abs_sub _ _).trans (add_le_add (hM x) le_rfl)
  have hZ : 1 ≤ Z := one_le_integral_exp_centered_of_bounded μ hf hM
  have hZp : 0 < Z := zero_lt_one.trans_le hZ
  have hd (x : X) : 0 < d x := div_pos (Real.exp_pos _) hZp
  have hdm : Measurable d := hF.exp.div_const Z
  have hdi : Integrable d μ := (integrable_exp_of_measurable_abs_le hF hFB).div_const Z
  have hInv (x : X) : (d x)⁻¹ = Z * Real.exp (-F x) := by
    rw [show d x = _ from rfl, inv_div, Real.exp_neg, div_eq_mul_inv]
  have hbMeas : Measurable b := Real.continuous_sqrt.measurable.comp hdm.inv
  have haMeas : Measurable a := (Real.continuous_sqrt.measurable.comp hdm).indicator hA
  have ha₀ (x : X) : 0 ≤ a x := by
    by_cases hx : x ∈ A <;> simp [a, hx, Real.sqrt_nonneg]
  have haSq : (fun x ↦ a x ^ 2) = A.indicator d := by
    funext x
    by_cases hx : x ∈ A <;> simp [a, hx, Real.sq_sqrt (hd x).le]
  have hbSq : (fun x ↦ b x ^ 2) = fun x ↦ Z * Real.exp (-F x) := by
    funext x
    rw [show b x = _ from rfl, Real.sq_sqrt (inv_nonneg.mpr (hd x).le), hInv]
  have haLp : MemLp a 2 μ := by
    apply (memLp_two_iff_integrable_sq haMeas.aestronglyMeasurable).mpr
    rw [haSq]
    exact hdi.indicator hA
  have hbLp : MemLp b 2 μ := by
    apply (memLp_two_iff_integrable_sq hbMeas.aestronglyMeasurable).mpr
    rw [hbSq]
    exact (integrable_exp_of_measurable_abs_le hF.neg (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hFB x)).const_mul Z
  have haInt : (∫ x, a x ^ 2 ∂μ) = (μ.tilted f).real A := by
    have hTilt : μ.tilted f = μ.withDensity (fun x ↦ ENNReal.ofReal (d x)) := by
      rw [← tilt_sub_const_eq μ f m]
      rfl
    rw [haSq, integral_indicator hA, hTilt, measureReal_def, withDensity_apply _ hA]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (hd x).le) (hdm.aestronglyMeasurable)]
  have hZK : Z ≤ K := integral_exp_le_of_secondMoment μ hF hFB hK hPos
  have hExpK : (∫ x, Real.exp (-F x) ∂μ) ≤ K := by
    apply integral_exp_le_of_secondMoment μ hF.neg (fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hFB x) hK
    simpa only [Pi.neg_apply, mul_neg, neg_mul] using hNeg
  have hbInt : (∫ x, b x ^ 2 ∂μ) ≤ K ^ 2 := by
    rw [hbSq, integral_const_mul, pow_two]
    exact mul_le_mul hZK hExpK (integral_nonneg fun _ ↦ (Real.exp_pos _).le) (zero_le_one.trans hK)
  have hProd : (fun x ↦ ‖a x‖ * ‖b x‖) = A.indicator (fun _ ↦ (1 : ℝ)) := by
    funext x
    rw [Real.norm_of_nonneg (ha₀ x), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hx : x ∈ A
    · simp only [a, indicator_of_mem hx, ← Real.sqrt_mul (hd x).le, mul_inv_cancel₀ (hd x).ne', Real.sqrt_one]
    · simp [a, hx]
  have h := integral_mul_norm_le_sqrt_integral_sq haLp hbLp
  rw [hProd, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, haInt] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbInt) (Real.sqrt_nonneg _)).trans_eq
    (by rw [Real.sqrt_sq (zero_le_one.trans hK), mul_comm]))

end NHBandPoisson
