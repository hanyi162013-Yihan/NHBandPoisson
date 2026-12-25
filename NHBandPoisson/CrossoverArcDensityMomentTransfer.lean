module

public import NHBandPoisson.CrossoverArcBridgeResponseLp
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! A square-integrable density transfers a Gaussian fourth-moment
bound to a second-moment bound under the tilted measure. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem eLpNorm_two_crossoverArc_withDensity_le {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (ρ : X→ℝ≥0∞) (hρ : Measurable ρ) (F : X→ℂ)
    (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 (μ.withDensity ρ) ≤
      (∫⁻ x, ρ x^(2:ℝ) ∂μ)^(1/4:ℝ)*eLpNorm F 4 μ := by
  have hF' : AEStronglyMeasurable F (μ.withDensity ρ) :=
    hF.mono_ac (withDensity_absolutelyContinuous μ ρ)
  have hPow : AEMeasurable (fun x ↦ ‖F x‖ₑ^(2:ℝ)) μ :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hF.enorm
  have hI : (∫⁻ x, ρ x*‖F x‖ₑ^(2:ℝ) ∂μ) ≤
      (∫⁻ x, ρ x^(2:ℝ) ∂μ)^(1/2:ℝ)*(∫⁻ x, ‖F x‖ₑ^(4:ℝ) ∂μ)^(1/2:ℝ) := by
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hρ.aemeasurable hPow
    simpa only [Pi.mul_apply,← ENNReal.rpow_mul,show (2:ℝ)*2=4 by norm_num] using h
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF',
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by simp) hF]
  norm_num only [ENNReal.toReal_ofNat]
  rw [lintegral_withDensity_eq_lintegral_mul₀ hρ.aemeasurable hPow]
  refine (ENNReal.rpow_le_rpow hI (by norm_num : (0:ℝ)≤1/2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/2),← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num

theorem memLp_two_crossoverArc_withDensity {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {ρ : X→ℝ≥0∞} (hρ : Measurable ρ)
    (hρ₂ : (∫⁻ x, ρ x^(2:ℝ) ∂μ)<∞) {F : X→ℂ} (hF : MemLp F 4 μ) :
    MemLp F 2 (μ.withDensity ρ) := by
  apply lt_of_le_of_lt
    (eLpNorm_two_crossoverArc_withDensity_le ρ hρ F hF.aestronglyMeasurable)
  exact ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hρ₂.ne) hF.eLpNorm_lt_top

end NHBandPoisson
