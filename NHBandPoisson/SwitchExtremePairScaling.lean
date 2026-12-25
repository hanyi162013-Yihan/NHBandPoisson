module

public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeExtremePair

/-! Positive scaling commutes with both actual dyadic extrema and
continuous bridge extrema. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace NHBandPoisson

theorem unitDyadicAbsSup_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (g : unitInterval → ℝ) :
    unitDyadicAbsSup (fun t ↦ c*g t) = c*unitDyadicAbsSup g := by
  unfold unitDyadicAbsSup
  calc
    _ = (ENNReal.ofReal c*(⨆ m, ⨆ i, ENNReal.ofReal |g (unitDyadicGrid m i)|)).toReal := by
      simp only [abs_mul,abs_of_nonneg hc,ENNReal.ofReal_mul hc,ENNReal.mul_iSup]
    _ = _ := by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc]

theorem unitDyadicUpperMaximum_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (g : unitInterval → ℝ) :
    unitDyadicUpperMaximum (fun t ↦ c*g t) = c*unitDyadicUpperMaximum g := by
  unfold unitDyadicUpperMaximum
  have he (t : unitInterval) : max 0 (c*g t) = c*max 0 (g t) := by
    rcases le_total 0 (g t) with h | h
    · rw [max_eq_right h,max_eq_right (mul_nonneg hc h)]
    · rw [max_eq_left h,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc h),mul_zero]
  simp_rw [he]
  exact unitDyadicAbsSup_mul_of_nonneg hc _

theorem unitDyadicExtremePair_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (g : unitInterval → ℝ) :
    unitDyadicExtremePair (fun t ↦ c*g t) = c • unitDyadicExtremePair g := by
  unfold unitDyadicExtremePair
  rw [unitDyadicUpperMaximum_mul_of_nonneg hc,
    show (fun t ↦ -(c*g t)) = (fun t ↦ c*(-g t)) from funext fun _ ↦ (mul_neg _ _).symm,
    unitDyadicUpperMaximum_mul_of_nonneg hc]
  rfl

theorem unitIntervalExtremePair_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (f : C(unitInterval, ℝ)) :
    unitIntervalExtremePair (c • f) = c • unitIntervalExtremePair f := by
  unfold unitIntervalExtremePair unitIntervalSupremum
  exact (smul_extremePair_csSup_eq hc ⟨‖f‖,fun t ↦ by
    simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm t⟩).symm

namespace PlanarPoissonSample

theorem poissonCountNormalizedSwitchBridgePathLimitLaw_map_extremePair :
    poissonCountNormalizedSwitchBridgePathLimitLaw.map unitIntervalExtremePair =
      poissonCountNormalizedSwitchBridgeExtremePairLimitLaw := by
  let c := (Real.sqrt (4/Real.pi))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  let T (f : C(unitInterval, ℝ)) := c • f
  let V (x : ℝ × ℝ) := c • x
  have hT : Continuous T := continuous_id.const_smul c
  have hV : Continuous V := continuous_id.const_smul c
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  apply ProbabilityMeasure.toMeasure_injective
  change (μ.map T).map unitIntervalExtremePair = (μ.map unitIntervalExtremePair).map V
  rw [Measure.map_map continuous_unitIntervalExtremePair.measurable hT.measurable,
    Measure.map_map hV.measurable continuous_unitIntervalExtremePair.measurable]
  congr 1
  funext f
  exact unitIntervalExtremePair_smul_of_nonneg hc f

end PlanarPoissonSample

end NHBandPoisson
