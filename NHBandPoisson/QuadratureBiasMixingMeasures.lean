module

public import NHBandPoisson.PoissonSwitchBridgeEnergyQuadratureResolvent
public import NHBandPoisson.RealProbabilityQuantile
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The positive resolvent defect gives a distribution on omitted
indices. A separate density on the unit interval supplies the
integration weight for the log-Laplace bias. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Interval BigOperators

namespace NHBandPoisson

def betaSixOneMeasure : Measure ℝ :=
  uniformUnitLevelMeasure.withDensity (fun s : ℝ ↦ ENNReal.ofReal (6*s^5))

theorem ae_mem_Ioo_betaSixOneMeasure :
    ∀ᵐ s ∂betaSixOneMeasure, s ∈ Ioo (0:ℝ) 1 :=
  (withDensity_absolutelyContinuous uniformUnitLevelMeasure _).ae_le ae_mem_Ioo_uniformUnitLevelMeasure

private theorem integral_betaSixOne_weight :
    (∫ s, (6:ℝ)*s^5 ∂uniformUnitLevelMeasure) = 1 := by
  rw [uniformUnitLevelMeasure,Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),intervalIntegral.integral_const_mul,integral_pow]
  norm_num

instance isProbabilityMeasure_betaSixOneMeasure : IsProbabilityMeasure betaSixOneMeasure := by
  constructor
  unfold betaSixOneMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  have hI : Integrable (fun s : ℝ ↦ (6:ℝ)*s^5) uniformUnitLevelMeasure := by
    refine Integrable.of_bound (by fun_prop) 6 ?_
    filter_upwards [ae_mem_Ioo_uniformUnitLevelMeasure] with s hs
    rw [Real.norm_of_nonneg (by positivity [hs.1])]
    exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hs.1.le hs.2.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_mem_Ioo_uniformUnitLevelMeasure.mono fun s hs ↦ by
    positivity [hs.1]),integral_betaSixOne_weight,ENNReal.ofReal_one]

theorem integral_betaSixOneMeasure_eq (F : ℝ → ℝ) :
    (∫ s, F s ∂betaSixOneMeasure) = ∫ s in (0:ℝ)..1, (6*s^5)*F s := by
  unfold betaSixOneMeasure
  have hM : Measurable (fun s : ℝ ↦ ENNReal.ofReal (6*s^5)) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hM (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hEq : (∫ s, (ENNReal.ofReal (6*s^5)).toReal • F s ∂uniformUnitLevelMeasure) =
      ∫ s, (6*s^5)*F s ∂uniformUnitLevelMeasure := by
    apply integral_congr_ae
    filter_upwards [ae_mem_Ioo_uniformUnitLevelMeasure] with s hs
    rw [ENNReal.toReal_ofReal (by positivity [hs.1]),smul_eq_mul]
  rw [hEq,uniformUnitLevelMeasure,Measure.restrict_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le zero_le_one]

namespace PlanarPoissonSample

def poissonSwitchBridgeEnergyQuadratureIndexWeight (N k : ℕ) : ℝ :=
  let x := poissonSwitchBridgeSineVariance (N+k)
  x^2*(poissonSwitchBridgeEnergyQuadraturePolynomial N x)^2/poissonSwitchBridgeEnergyQuadratureSixthDefect N

theorem poissonSwitchBridgeEnergyQuadratureIndexWeight_nonneg (N k : ℕ) :
    0 ≤ poissonSwitchBridgeEnergyQuadratureIndexWeight N k :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (poissonSwitchBridgeEnergyQuadratureSixthDefect_pos N).le

theorem summable_poissonSwitchBridgeEnergyQuadratureIndexWeight (N : ℕ) :
    Summable (poissonSwitchBridgeEnergyQuadratureIndexWeight N) :=
  (summable_poissonSwitchBridgeEnergy_quadrature_weighted_square N).div_const _

theorem tsum_poissonSwitchBridgeEnergyQuadratureIndexWeight (N : ℕ) :
    ∑' k : ℕ, poissonSwitchBridgeEnergyQuadratureIndexWeight N k = 1 := by
  unfold poissonSwitchBridgeEnergyQuadratureIndexWeight
  rw [tsum_div_const,← poissonSwitchBridgeEnergyQuadratureSixthDefect_eq_tsum,
    div_self (poissonSwitchBridgeEnergyQuadratureSixthDefect_pos N).ne']

def poissonSwitchBridgeEnergyQuadratureIndexLaw (N : ℕ) : ProbabilityMeasure ℕ :=
  ⟨Measure.count.withDensity (fun k ↦ ENNReal.ofReal (poissonSwitchBridgeEnergyQuadratureIndexWeight N k)),
    ⟨by rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,lintegral_count,
      ← ENNReal.ofReal_tsum_of_nonneg (poissonSwitchBridgeEnergyQuadratureIndexWeight_nonneg N)
        (summable_poissonSwitchBridgeEnergyQuadratureIndexWeight N),
      tsum_poissonSwitchBridgeEnergyQuadratureIndexWeight,ENNReal.ofReal_one]⟩⟩

theorem integral_poissonSwitchBridgeEnergyQuadratureIndexLaw (N : ℕ) {F : ℕ → ℝ}
    (hF : Integrable F (poissonSwitchBridgeEnergyQuadratureIndexLaw N : Measure ℕ)) :
    (∫ k, F k ∂(poissonSwitchBridgeEnergyQuadratureIndexLaw N : Measure ℕ)) =
      ∑' k, poissonSwitchBridgeEnergyQuadratureIndexWeight N k*F k := by
  let μ := (poissonSwitchBridgeEnergyQuadratureIndexLaw N : Measure ℕ)
  rw [integral_countable hF]
  apply tsum_congr
  intro k
  have he : μ.real {k} = poissonSwitchBridgeEnergyQuadratureIndexWeight N k := by
    change (Measure.count.withDensity
      (fun j ↦ ENNReal.ofReal (poissonSwitchBridgeEnergyQuadratureIndexWeight N j))).real {k} = _
    rw [measureReal_def,withDensity_apply _ (measurableSet_singleton k),Measure.restrict_singleton,
      lintegral_smul_measure,lintegral_dirac,Measure.count_singleton,one_smul,
      ENNReal.toReal_ofReal (poissonSwitchBridgeEnergyQuadratureIndexWeight_nonneg N k)]
  rw [he,smul_eq_mul]

end PlanarPoissonSample

end NHBandPoisson
