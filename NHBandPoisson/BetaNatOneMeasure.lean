module

public import NHBandPoisson.RealProbabilityQuantile
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A power density on the unit interval supplies the mixing law
for the integrated quadrature resolvent error. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval

namespace NHBandPoisson

def betaNatOneMeasure (m : ℕ) : Measure ℝ :=
  uniformUnitLevelMeasure.withDensity (fun s : ℝ ↦ ENNReal.ofReal (((m:ℝ)+1)*s^m))

theorem ae_mem_Ioo_betaNatOneMeasure (m : ℕ) :
    ∀ᵐ s ∂betaNatOneMeasure m, s ∈ Ioo (0:ℝ) 1 :=
  (withDensity_absolutelyContinuous uniformUnitLevelMeasure _).ae_le ae_mem_Ioo_uniformUnitLevelMeasure

private theorem integral_betaNatOne_weight (m : ℕ) :
    (∫ s, ((m:ℝ)+1)*s^m ∂uniformUnitLevelMeasure) = 1 := by
  rw [uniformUnitLevelMeasure,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),intervalIntegral.integral_const_mul,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero m),sub_zero,mul_one_div]
  exact div_self (by positivity)

instance isProbabilityMeasure_betaNatOneMeasure (m : ℕ) : IsProbabilityMeasure (betaNatOneMeasure m) := by
  constructor
  unfold betaNatOneMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hI : Integrable (fun s : ℝ ↦ ((m:ℝ)+1)*s^m) uniformUnitLevelMeasure := by
    refine Integrable.of_bound (by fun_prop) ((m:ℝ)+1) ?_
    filter_upwards [ae_mem_Ioo_uniformUnitLevelMeasure] with s hs
    rw [Real.norm_of_nonneg (by positivity [hs.1])]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hs.1.le hs.2.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_mem_Ioo_uniformUnitLevelMeasure.mono fun s hs ↦ by
    positivity [hs.1]),integral_betaNatOne_weight,ENNReal.ofReal_one]

theorem integral_betaNatOneMeasure_eq (m : ℕ) (F : ℝ → ℝ) :
    (∫ s, F s ∂betaNatOneMeasure m) = ∫ s in (0:ℝ)..1, (((m:ℝ)+1)*s^m)*F s := by
  unfold betaNatOneMeasure
  have hM : Measurable (fun s : ℝ ↦ ENNReal.ofReal (((m:ℝ)+1)*s^m)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hM (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have he : (∫ s, (ENNReal.ofReal (((m:ℝ)+1)*s^m)).toReal • F s ∂uniformUnitLevelMeasure) =
      ∫ s, (((m:ℝ)+1)*s^m)*F s ∂uniformUnitLevelMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_mem_Ioo_uniformUnitLevelMeasure] with s hs
    rw [ENNReal.toReal_ofReal (by positivity [hs.1]),smul_eq_mul]
  rw [he,uniformUnitLevelMeasure,Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one]

end NHBandPoisson
