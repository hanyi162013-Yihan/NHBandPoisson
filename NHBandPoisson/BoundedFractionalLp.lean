module

public import NHBandPoisson.FractionalProductEnvelope
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Passing from a fractional moment of bounded coordinates to moments
of their finite sum. -/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

theorem le_halfPower_mul_halfPower_of_le_two {x a b : ℝ≥0∞} (ha : x≤a) (hb : x≤b) :
    x≤a^(1/2 : ℝ)*b^(1/2 : ℝ) := by
  have h := mul_le_mul' (ENNReal.rpow_le_rpow ha (by norm_num : (0:ℝ)≤1/2))
    (ENNReal.rpow_le_rpow hb (by norm_num : (0:ℝ)≤1/2))
  simpa only [← ENNReal.rpow_add_of_nonneg (1/2 : ℝ) (1/2 : ℝ) (by norm_num) (by norm_num),
    show (1/2 : ℝ)+1/2=1 by norm_num,ENNReal.rpow_one] using h

theorem lintegral_ofReal_norm_pow_le_of_bounded_smallPower
    (μ : Measure Ω) (f : Ω → ℂ) {k : ℕ} {q B : ℝ}
    (hq : 0≤q) (hk : 2*q≤k) (hB : 0≤B) (h : ∀ᵐ x ∂μ, ‖f x‖≤B) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^k) ∂μ)≤
      ENNReal.ofReal (B^((k:ℝ)-2*q))*(∫⁻ x, scalarSquarePower q (f x) ∂μ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  rw [scalarSquarePower_eq_ofReal_norm_rpow,← ENNReal.ofReal_mul (Real.rpow_nonneg hB _)]
  apply ENNReal.ofReal_le_ofReal
  have hq' : 0≤2*q := by positivity
  have hDiff : 0≤(k:ℝ)-2*q := sub_nonneg.mpr hk
  calc
    _ = ‖f x‖^((k:ℝ)-2*q)*‖f x‖^(2*q) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) hDiff hq',sub_add_cancel,Real.rpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (norm_nonneg _) hx hDiff)
      (Real.rpow_nonneg (norm_nonneg _) _)

theorem eLpNorm_nat_eq_lintegral_ofReal_norm_pow (μ : Measure Ω) (f : Ω → ℂ)
    (hf : Measurable f) {k : ℕ} (hk : 0<k) :
    eLpNorm f (k:ℝ≥0∞) μ = (∫⁻ x, ENNReal.ofReal (‖f x‖^k) ∂μ)^(1/(k:ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by exact_mod_cast hk.ne') (ENNReal.natCast_ne_top k)
    hf.aestronglyMeasurable,ENNReal.toReal_natCast]
  have he (x : Ω) : ‖f x‖ₑ ^ (k:ℝ)=ENNReal.ofReal (‖f x‖^k) := by
    rw [← ofReal_norm,ENNReal.rpow_natCast,ENNReal.ofReal_pow (norm_nonneg _)]
  simp only [he]

theorem lintegral_ofReal_norm_sum_pow_le {I : Type*} [Fintype I] (μ : Measure Ω)
    (f : I → Ω → ℂ) (hf : ∀ i, Measurable (f i)) {k : ℕ} (hk : 0<k) :
    (∫⁻ x, ENNReal.ofReal (‖∑ i, f i x‖^k) ∂μ)≤
      (∑ i, (∫⁻ x, ENNReal.ofReal (‖f i x‖^k) ∂μ)^(1/(k:ℝ)))^k := by
  have hSum' : Measurable (fun x ↦ ∑ i, f i x) := Finset.measurable_fun_sum _ (fun i _ ↦ hf i)
  have hSum : Measurable (∑ i, f i) := by simpa only [← Finset.sum_apply] using hSum'
  have hOne : (1:ℝ≥0∞)≤k := by exact_mod_cast hk
  have h := eLpNorm_sum_le (μ := μ) (f := f) (s := Finset.univ) hOne
  rw [eLpNorm_nat_eq_lintegral_ofReal_norm_pow μ _ hSum hk] at h
  simp only [Finset.sum_apply] at h
  have hi (i : I) := eLpNorm_nat_eq_lintegral_ofReal_norm_pow μ (f i) (hf i) hk
  simp only [hi] at h
  have h' := ENNReal.rpow_le_rpow h (Nat.cast_nonneg k)
  rw [← ENNReal.rpow_mul,show (1/(k:ℝ))*(k:ℝ)=1 by field_simp [(Nat.cast_pos.mpr hk : (0:ℝ)<k).ne'],
    ENNReal.rpow_one,ENNReal.rpow_natCast] at h'
  exact h'

theorem lintegral_ofReal_nonneg_mul_le_root_sq (μ : Measure Ω) (f g : Ω → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ x, 0≤f x) (hg₀ : ∀ x, 0≤g x) :
    (∫⁻ x, ENNReal.ofReal (f x*g x) ∂μ)≤
      (∫⁻ x, ENNReal.ofReal (f x^2) ∂μ)^(1/2 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (g x^2) ∂μ)^(1/2 : ℝ) := by
  have hRoot (t : ℝ) (ht : 0≤t) : (ENNReal.ofReal (t^2))^(1/2 : ℝ)=ENNReal.ofReal t := by
    rw [← Real.rpow_natCast,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← Real.rpow_mul ht]
    norm_num
  have h := ENNReal.lintegral_mul_norm_pow_le
    (μ := μ) (f := fun x ↦ ENNReal.ofReal (f x^2)) (g := fun x ↦ ENNReal.ofReal (g x^2))
    (ENNReal.measurable_ofReal.comp (hf.pow_const (2:ℕ))).aemeasurable
    (ENNReal.measurable_ofReal.comp (hg.pow_const (2:ℕ))).aemeasurable
    (by norm_num : (0:ℝ)≤1/2) (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  refine le_trans ?_ h
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (f x*g x)≤(ENNReal.ofReal (f x^2))^(1/2 : ℝ)*(ENNReal.ofReal (g x^2))^(1/2 : ℝ)
  rw [hRoot (f x) (hf₀ x),hRoot (g x) (hg₀ x),ENNReal.ofReal_mul (hf₀ x)]

end NHBandPoisson
