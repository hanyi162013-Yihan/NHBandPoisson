module

public import NHBandPoisson.FractionalMomentMonotonicity

/-! Twice applying Cauchy--Schwarz separates an inverse spectral mark
from the two pinned vector coordinates. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

variable {Ω : Type*} [MeasurableSpace Ω]

theorem lintegral_three_le_two_four_four (μ : Measure Ω) {a b c : Ω → ℝ≥0∞}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    (∫⁻ ω,a ω*(b ω*c ω) ∂μ)≤
      (∫⁻ ω,(a ω)^(2:ℝ) ∂μ)^(1/2:ℝ)*
        ((∫⁻ ω,(b ω)^(4:ℝ) ∂μ)^(1/4:ℝ)*(∫⁻ ω,(c ω)^(4:ℝ) ∂μ)^(1/4:ℝ)) := by
  have h₂ : (2:ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩
  have hOuter := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h₂ ha.aemeasurable (hb.mul hc).aemeasurable
  have hInner := ENNReal.lintegral_mul_le_Lp_mul_Lq μ h₂
    (hb.pow_const (2:ℝ)).aemeasurable (hc.pow_const (2:ℝ)).aemeasurable
  have hPow (x : ℝ≥0∞) : (x^(2:ℝ))^(2:ℝ)=x^(4:ℝ) := by rw [← ENNReal.rpow_mul]; norm_num
  simp only [Pi.mul_apply,hPow] at hInner
  simp only [Pi.mul_apply,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)] at hOuter
  refine hOuter.trans (mul_le_mul' le_rfl ((ENNReal.rpow_le_rpow hInner (by norm_num)).trans_eq ?_))
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),← ENNReal.rpow_mul,← ENNReal.rpow_mul]
  norm_num

/-- A nonnegative measurable density can be included in all four integrals. -/
theorem lintegral_weighted_three_le_two_four_four (μ : Measure Ω) {w a b c : Ω → ℝ≥0∞}
    (hw : Measurable w) (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    (∫⁻ ω,w ω*(a ω*(b ω*c ω)) ∂μ)≤
      (∫⁻ ω,w ω*(a ω)^(2:ℝ) ∂μ)^(1/2:ℝ)*
        ((∫⁻ ω,w ω*(b ω)^(4:ℝ) ∂μ)^(1/4:ℝ)*(∫⁻ ω,w ω*(c ω)^(4:ℝ) ∂μ)^(1/4:ℝ)) := by
  have h := lintegral_three_le_two_four_four (μ.withDensity w) ha hb hc
  have hP : Measurable (fun ω ↦ a ω*(b ω*c ω)) := ha.mul (hb.mul hc)
  rw [lintegral_withDensity_eq_lintegral_mul μ hw hP,
    lintegral_withDensity_eq_lintegral_mul μ hw (ha.pow_const (2:ℝ)),
    lintegral_withDensity_eq_lintegral_mul μ hw (hb.pow_const (4:ℝ)),
    lintegral_withDensity_eq_lintegral_mul μ hw (hc.pow_const (4:ℝ))] at h
  exact h

end NHBandPoisson
