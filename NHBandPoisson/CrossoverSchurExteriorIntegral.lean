module

public import NHBandPoisson.CrossoverRetainedSchurSmallEvents

/-! Exterior second moments control removal of a summand of the full
measure, also for complex multiplicative insertions. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem enorm_integral_sub_of_measure_add_and_square_envelope
    {Ω : Type*} [MeasurableSpace Ω] (P₀ P₁ : Measure Ω)
    (f w : Ω→ℂ) (g : Ω→ℝ≥0∞) (hf : Measurable f) (hw : Measurable w) (hg : Measurable g)
    (hPoint : ∀ x,‖f x‖ₑ≤‖w x‖ₑ*g x)
    {H K E : ℝ≥0∞} (hH : H≠⊤) (hK : K≠⊤)
    (hW : (∫⁻ x,‖w x‖ₑ^2 ∂(P₀+P₁))≤K)
    (hG : (∫⁻ x,(g x)^2 ∂(P₀+P₁))≤H)
    (hOutside : (∫⁻ x,(g x)^2 ∂P₁)≤E) :
    Integrable f (P₀+P₁) ∧ Integrable f P₀ ∧
      ‖(∫ x,f x ∂(P₀+P₁))-(∫ x,f x ∂P₀)‖ₑ≤K^(1/2:ℝ)*E^(1/2:ℝ) := by
  have hFin : (∫⁻ x,‖f x‖ₑ ∂(P₀+P₁))<⊤ := by
    refine (((lintegral_mono hPoint).trans
      (ginibreLIntegral_mul_le_sq (P₀+P₁) hw.enorm.aemeasurable hg.aemeasurable)).trans
        (mul_le_mul' (ENNReal.rpow_le_rpow hW (by norm_num))
          (ENNReal.rpow_le_rpow hG (by norm_num)))).trans_lt ?_
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hH))
  have hI : Integrable f (P₀+P₁) := ⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr hFin⟩
  have h₀ : P₀≤P₀+P₁ := le_add_of_nonneg_right bot_le
  have h₁ : P₁≤P₀+P₁ := le_add_of_nonneg_left bot_le
  have hI₀ := hI.mono_measure h₀
  have hI₁ := hI.mono_measure h₁
  have hW₁ : (∫⁻ x,‖w x‖ₑ^2 ∂P₁)≤K := (lintegral_mono' h₁ le_rfl).trans hW
  refine ⟨hI,hI₀,?_⟩
  rw [integral_add_measure hI₀ hI₁,add_sub_cancel_left]
  exact ((enorm_integral_le_lintegral_enorm f).trans ((lintegral_mono hPoint).trans
    (ginibreLIntegral_mul_le_sq P₁ hw.enorm.aemeasurable hg.aemeasurable))).trans
      (mul_le_mul' (ENNReal.rpow_le_rpow hW₁ (by norm_num)) (ENNReal.rpow_le_rpow hOutside (by norm_num)))

end NHBandPoisson
