module

public import NHBandPoisson.CrossoverRetainedSchurSmallEvents

/-! Fourth moments of the angular amplitude and the absolute Schur
integral bound their joint contribution on exceptional exterior events. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem lintegral_mul_le_of_square_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {f g : Ω→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {K H : ℝ≥0∞} (hK : (∫⁻ x,(f x)^2 ∂μ)≤K) (hH : (∫⁻ x,(g x)^2 ∂μ)≤H) :
    (∫⁻ x,f x*g x ∂μ)≤K^(1/2:ℝ)*H^(1/2:ℝ) :=
  (ginibreLIntegral_mul_le_sq μ hf.aemeasurable hg.aemeasurable).trans
    (mul_le_mul' (ENNReal.rpow_le_rpow hK (by norm_num)) (ENNReal.rpow_le_rpow hH (by norm_num)))

theorem setLIntegral_mul_le_of_fourth_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Set Ω) {f g : Ω→ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    {K H : ℝ≥0∞} (hK : (∫⁻ x,(f x)^4 ∂μ)≤K) (hH : (∫⁻ x,(g x)^4 ∂μ)≤H) :
    (∫⁻ x in D,f x*g x ∂μ)≤(K^(1/2:ℝ)*H^(1/2:ℝ))^(1/2:ℝ)*(μ D)^(1/2:ℝ) := by
  have hMix : (∫⁻ x in D,(f x*g x)^2 ∂μ)≤K^(1/2:ℝ)*H^(1/2:ℝ) := by
    simp_rw [mul_pow]
    apply lintegral_mul_le_of_square_bounds (μ.restrict D) (hf.pow_const 2) (hg.pow_const 2)
    · simpa only [← pow_mul] using (lintegral_mono' Measure.restrict_le_self le_rfl).trans hK
    · simpa only [← pow_mul] using (lintegral_mono' Measure.restrict_le_self le_rfl).trans hH
  have h := lintegral_mul_le_of_square_bounds (μ.restrict D) (hf.mul hg)
    (measurable_const (a := (1:ℝ≥0∞))) hMix (H:=μ D) (by simp)
  simpa only [Pi.mul_apply,mul_one] using h

theorem lintegral_le_of_good_and_bad_schur_moments {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {D : Set Ω} (hD : MeasurableSet D) {e f g₁ g₀ : Ω→ℝ≥0∞}
    (hf : Measurable f) (hg₁ : Measurable g₁) (hg₀ : Measurable g₀)
    (hGood : ∀ᵐ x ∂μ.restrict Dᶜ,e x≤f x*g₁ x)
    (hBad : ∀ᵐ x ∂μ.restrict D,e x≤f x*g₀ x)
    {K₂ H₂ K₄ H₄ : ℝ≥0∞}
    (hK₂ : (∫⁻ x,(f x)^2 ∂μ)≤K₂) (hH₂ : (∫⁻ x,(g₁ x)^2 ∂μ)≤H₂)
    (hK₄ : (∫⁻ x,(f x)^4 ∂μ)≤K₄) (hH₄ : (∫⁻ x,(g₀ x)^4 ∂μ)≤H₄) :
    (∫⁻ x,e x ∂μ)≤K₂^(1/2:ℝ)*H₂^(1/2:ℝ)+
      (K₄^(1/2:ℝ)*H₄^(1/2:ℝ))^(1/2:ℝ)*(μ D)^(1/2:ℝ) := by
  rw [← lintegral_add_compl e hD,add_comm]
  refine add_le_add ((lintegral_mono_ae hGood).trans ?_) ((lintegral_mono_ae hBad).trans ?_)
  · exact (lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (lintegral_mul_le_of_square_bounds μ hf hg₁ hK₂ hH₂)
  · exact setLIntegral_mul_le_of_fourth_bounds μ D hf hg₀ hK₄ hH₄

end NHBandPoisson
