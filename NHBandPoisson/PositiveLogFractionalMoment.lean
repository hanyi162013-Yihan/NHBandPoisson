module

public import NHBandPoisson.GaussianInverseMoment

/-! Turn a polynomial fractional-moment bound into a logarithmic moment
bound by a deterministic cutoff. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem log_le_fractionalMoment_cutoff {p D t : ℝ}
    (hp : 0<p) (hD : 1≤D) (ht : 0≤t) :
    Real.log t ≤ Real.log D/p + (1/(p*D))*t^p := by
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  by_cases h : t=0
  · subst t
    rw [Real.log_zero, Real.zero_rpow hp.ne']
    positivity [Real.log_nonneg hD]
  have ht₀ : 0<t := lt_of_le_of_ne ht (Ne.symm h)
  have hPow : 0<t^p := Real.rpow_pos_of_pos ht₀ _
  have hLog := Real.log_le_sub_one_of_pos (div_pos hPow hD₀)
  rw [Real.log_div hPow.ne' hD₀.ne', Real.log_rpow ht₀] at hLog
  have hCut : (Real.log D/p + (1/(p*D))*t^p)*p = Real.log D + t^p/D := by
    field_simp
  have h := (le_div_iff₀ hp).mpr (show Real.log t*p≤Real.log D+t^p/D by linarith)
  rwa [← hCut,mul_div_cancel_right₀ _ hp.ne'] at h

/-- If the expected (p)-th power is at most (D), the expected positive
logarithm is at most ((log D+1)/p). -/
theorem lintegral_positiveLog_le_of_fractionalMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {t : Ω → ℝ} (ht : Measurable t) (ht₀ : ∀ x, 0≤t x)
    {p D : ℝ} (hp : 0<p) (hD : 1≤D)
    (hMom : (∫⁻ x, ENNReal.ofReal ((t x)^p) ∂μ) ≤ ENNReal.ofReal D) :
    (∫⁻ x, ENNReal.ofReal (Real.log (t x)) ∂μ) ≤
      ENNReal.ofReal ((Real.log D+1)/p) := by
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  let a : ℝ := Real.log D/p
  let b : ℝ := 1/(p*D)
  let G (x : Ω) := ENNReal.ofReal ((t x)^p)
  have ha : 0≤a := div_nonneg (Real.log_nonneg hD) hp.le
  have hb : 0≤b := by unfold b; positivity
  have hG : Measurable G := ENNReal.measurable_ofReal.comp ((measurable_realRpow_const p).comp ht)
  have hBound (x : Ω) : ENNReal.ofReal (Real.log (t x))≤ENNReal.ofReal a+ENNReal.ofReal b*G x := by
    rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add ha (by positivity [Real.rpow_nonneg (ht₀ x) p])]
    exact ENNReal.ofReal_le_ofReal (log_le_fractionalMoment_cutoff hp hD (ht₀ x))
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal a+ENNReal.ofReal b*G x ∂μ := lintegral_mono hBound
    _ = ENNReal.ofReal a+ENNReal.ofReal b*(∫⁻ x, G x ∂μ) := by
      rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,lintegral_const_mul _ hG]
    _ ≤ ENNReal.ofReal a+ENNReal.ofReal b*ENNReal.ofReal D :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hMom zero_le)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_add ha (mul_nonneg hb hD₀.le)]
      congr 1
      unfold a b
      field_simp

theorem lintegral_positiveLog_le_of_polynomialMoment {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {t : Ω → ℝ} (ht : Measurable t)
    (ht₀ : ∀ x, 0≤t x) {p C m : ℝ} (hp : 0<p) (hC : 1≤C) (hm : 1≤m) (k : ℕ)
    (hMom : (∫⁻ x, ENNReal.ofReal ((t x)^p) ∂μ) ≤ ENNReal.ofReal (C*m^k)) :
    (∫⁻ x, ENNReal.ofReal (Real.log (t x)) ∂μ) ≤
      ENNReal.ofReal (((k:ℝ)+(Real.log C+1)/Real.log 2)/p*Real.log (2*m)) := by
  have hm₀ : 0<m := zero_lt_one.trans_le hm
  have hC₀ : 0<C := zero_lt_one.trans_le hC
  let D := C*m^k
  have hD : 1≤D := by
    simpa only [one_mul] using mul_le_mul hC (one_le_pow₀ hm : 1≤m^k) zero_le_one hC₀.le
  refine (lintegral_positiveLog_le_of_fractionalMoment μ ht ht₀ hp hD hMom).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have hLog : Real.log 2≤Real.log (2*m) := Real.log_le_log (by norm_num) (by linarith)
  have hLogm : Real.log m≤Real.log (2*m) := Real.log_le_log hm₀ (by linarith)
  have hLog₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hCoeff : 0≤(Real.log C+1)/Real.log 2 := by positivity [Real.log_nonneg hC]
  have hLogC := mul_le_mul_of_nonneg_left hLog hCoeff
  rw [div_mul_cancel₀ _ hLog₂.ne'] at hLogC
  unfold D
  rw [Real.log_mul hC₀.ne' (pow_pos hm₀ _).ne',Real.log_pow]
  apply (div_le_iff₀ hp).mpr
  have hAlgebra :
      (((k:ℝ)+(Real.log C+1)/Real.log 2)/p*Real.log (2*m))*p =
        (k:ℝ)*Real.log (2*m)+((Real.log C+1)/Real.log 2)*Real.log (2*m) := by field_simp
  rw [hAlgebra]
  linarith [mul_le_mul_of_nonneg_left hLogm (Nat.cast_nonneg k : (0:ℝ)≤k)]

end NHBandPoisson
