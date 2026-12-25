module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Cauchy–Schwarz removes an almost surely positive finite mark from
an event under a measure. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace NHBandPoisson

theorem measure_le_marked_moments {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {S U : Set X} (hS : S⊆U) {w : X → ℝ≥0∞} (hw : Measurable w)
    (hW : ∀ᵐ x ∂μ.restrict S, w x≠0 ∧ w x≠⊤) :
    μ S ≤ (∫⁻ x in U, (w x)⁻¹ ∂μ)^(1/2:ℝ) * (∫⁻ x in S, w x ∂μ)^(1/2:ℝ) := by
  have hc := ENNReal.lintegral_mul_norm_pow_le (hw.inv.aemeasurable (μ := μ.restrict S))
    (hw.aemeasurable (μ := μ.restrict S)) (by norm_num : (0:ℝ)≤1/2)
    (by norm_num : (0:ℝ)≤1/2) (by norm_num)
  have he : (∫⁻ x in S, ((w x)⁻¹)^(1/2:ℝ)*(w x)^(1/2:ℝ) ∂μ)=μ S := by
    have hE : ∀ᵐ x ∂μ.restrict S, ((w x)⁻¹)^(1/2:ℝ)*(w x)^(1/2:ℝ)=1 := by
      filter_upwards [hW] with x h
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),
        ENNReal.inv_mul_cancel h.1 h.2,ENNReal.one_rpow]
    rw [lintegral_congr_ae hE,lintegral_const,Measure.restrict_apply_univ,one_mul]
  change (∫⁻ x in S, ((w x)⁻¹)^(1/2:ℝ)*(w x)^(1/2:ℝ) ∂μ)≤
    (∫⁻ x in S, (w x)⁻¹ ∂μ)^(1/2:ℝ)*(∫⁻ x in S, w x ∂μ)^(1/2:ℝ) at hc
  rw [he] at hc
  refine hc.trans (mul_le_mul_of_nonneg_right ?_ zero_le)
  exact ENNReal.rpow_le_rpow
    (lintegral_mono' (Measure.restrict_mono hS le_rfl) le_rfl) (by norm_num)

end NHBandPoisson
