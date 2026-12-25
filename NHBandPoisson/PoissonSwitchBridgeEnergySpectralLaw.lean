module

public import NHBandPoisson.PoissonSwitchBridgeSineCoordinates
public import NHBandPoisson.UnitIntervalSineParseval
public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeEnergyMean
public import Mathlib.Probability.Independence.InfinitePi

/-! The bridge energy law is a weighted sum of the squares of
independent standard Gaussian variables. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal NNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeSineVariance (n : ℕ) : ℝ :=
  poissonSwitchVarianceRate/(unitIntervalSineFrequency n)^2

theorem poissonSwitchBridgeSineVariance_pos (n : ℕ) : 0 < poissonSwitchBridgeSineVariance n :=
  div_pos poissonSwitchVarianceRate_pos (pow_pos (unitIntervalSineFrequency_pos n) 2)

def poissonSwitchBridgeStandardSineCoordinate (n : ℕ) (f : C(unitInterval, ℝ)) : ℝ :=
  (Real.sqrt (poissonSwitchBridgeSineVariance n))⁻¹*unitIntervalSineCoordinate n f

theorem measurable_poissonSwitchBridgeStandardSineCoordinate (n : ℕ) :
    Measurable (poissonSwitchBridgeStandardSineCoordinate n) :=
  (unitIntervalSineCoordinate n).continuous.measurable.const_mul _

theorem map_poissonSwitchBridgeStandardSineCoordinate (n : ℕ) :
    (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).map (poissonSwitchBridgeStandardSineCoordinate n) =
      gaussianReal 0 1 := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let V := poissonSwitchBridgeSineVariance n
  let c := (Real.sqrt V)⁻¹
  have hV : 0 < V := poissonSwitchBridgeSineVariance_pos n
  have hS : Measurable (fun x : ℝ ↦ c*x) := measurable_id.const_mul c
  change μ.map ((fun x : ℝ ↦ c*x) ∘ unitIntervalSineCoordinate n) = _
  rw [← Measure.map_map hS (unitIntervalSineCoordinate n).continuous.measurable,
    poissonSwitchBrownianBridgePathLaw_map_sineCoordinate,gaussianReal_map_const_mul,mul_zero]
  congr 1
  apply NNReal.eq
  change c^2*(V.toNNReal:ℝ) = 1
  rw [Real.coe_toNNReal _ hV.le]
  unfold c
  rw [inv_pow,Real.sq_sqrt hV.le,inv_mul_cancel₀ hV.ne']

theorem iIndepFun_poissonSwitchBridgeStandardSineCoordinate :
    iIndepFun poissonSwitchBridgeStandardSineCoordinate (poissonSwitchBrownianBridgePathLaw:Measure _) :=
  iIndepFun_poissonSwitchBrownianBridge_sineCoordinates.comp
    (fun n x ↦ (Real.sqrt (poissonSwitchBridgeSineVariance n))⁻¹*x)
    (fun _ ↦ measurable_id.const_mul _)

def standardGaussianSequenceLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

theorem map_poissonSwitchBridgeStandardSineCoordinates :
    (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).map
      (fun f n ↦ poissonSwitchBridgeStandardSineCoordinate n f) = standardGaussianSequenceLaw := by
  rw [iIndepFun_poissonSwitchBridgeStandardSineCoordinate.map_fun_eq_infinitePi_map
    measurable_poissonSwitchBridgeStandardSineCoordinate]
  simp only [map_poissonSwitchBridgeStandardSineCoordinate,standardGaussianSequenceLaw]

def poissonSwitchBridgeWeightedSquareSeries (w : ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  (∑' n : ℕ, ENNReal.ofReal (w n*(x n)^2)).toReal

theorem measurable_poissonSwitchBridgeWeightedSquareSeries (w : ℕ → ℝ) :
    Measurable (poissonSwitchBridgeWeightedSquareSeries w) := by
  have hm (n : ℕ) : Measurable (fun x : ℕ → ℝ ↦ w n*(x n)^2) :=
    (((measurable_pi_apply n : Measurable (fun x : ℕ → ℝ ↦ x n)).pow_const 2).const_mul (w n))
  exact (Measurable.ennreal_tsum fun n ↦ (hm n).ennreal_ofReal).ennreal_toReal

theorem hasSum_weighted_poissonSwitchBridgeStandardSineCoordinate_sq
    (f : C(unitInterval, ℝ)) (a : ℝ) :
    HasSum (fun n ↦ (a*poissonSwitchBridgeSineVariance n)*(poissonSwitchBridgeStandardSineCoordinate n f)^2)
      (a*unitIntervalPathEnergy f) := by
  refine ((hasSum_unitIntervalSineCoordinate_sq f).mul_left a).congr_fun fun n ↦ ?_
  let V := poissonSwitchBridgeSineVariance n
  have hV : 0 < V := poissonSwitchBridgeSineVariance_pos n
  change (a*V)*(((Real.sqrt V)⁻¹)*unitIntervalSineCoordinate n f)^2 =
    a*(unitIntervalSineCoordinate n f)^2
  rw [mul_pow,inv_pow,Real.sq_sqrt hV.le]
  field_simp

theorem poissonSwitchBridgeWeightedSquareSeries_standardSineCoordinates
    (f : C(unitInterval, ℝ)) {a : ℝ} (ha : 0 ≤ a) :
    poissonSwitchBridgeWeightedSquareSeries (fun n ↦ a*poissonSwitchBridgeSineVariance n)
      (fun n ↦ poissonSwitchBridgeStandardSineCoordinate n f) = a*unitIntervalPathEnergy f := by
  have h := hasSum_weighted_poissonSwitchBridgeStandardSineCoordinate_sq f a
  have hN (n : ℕ) : 0 ≤ (a*poissonSwitchBridgeSineVariance n)*(poissonSwitchBridgeStandardSineCoordinate n f)^2 :=
    mul_nonneg (mul_nonneg ha (poissonSwitchBridgeSineVariance_pos n).le) (sq_nonneg _)
  unfold poissonSwitchBridgeWeightedSquareSeries
  rw [← ENNReal.ofReal_tsum_of_nonneg hN h.summable,h.tsum_eq,ENNReal.toReal_ofReal]
  exact mul_nonneg ha (integral_nonneg fun _ ↦ sq_nonneg _)

theorem poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_gaussianSquareSeries :
    (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ) =
      standardGaussianSequenceLaw.map (poissonSwitchBridgeWeightedSquareSeries
        (fun n ↦ (4/Real.pi)⁻¹*poissonSwitchBridgeSineVariance n)) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let c := (Real.sqrt (4/Real.pi))⁻¹
  let S (f : C(unitInterval, ℝ)) := c • f
  let Z (f : C(unitInterval, ℝ)) (n : ℕ) := poissonSwitchBridgeStandardSineCoordinate n f
  let W := poissonSwitchBridgeWeightedSquareSeries (fun n ↦ (4/Real.pi)⁻¹*poissonSwitchBridgeSineVariance n)
  have hS : Measurable S := (show Continuous S from continuous_id.const_smul c).measurable
  have hZ : Measurable Z := Measurable.of_eval measurable_poissonSwitchBridgeStandardSineCoordinate
  have hW : Measurable W := measurable_poissonSwitchBridgeWeightedSquareSeries _
  have hE := continuous_unitIntervalPathEnergy.measurable
  have hC : c^2 = (4/Real.pi)⁻¹ := by
    unfold c
    rw [inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 4/Real.pi)]
  change (μ.map S).map unitIntervalPathEnergy = standardGaussianSequenceLaw.map W
  rw [Measure.map_map hE hS,← map_poissonSwitchBridgeStandardSineCoordinates,
    show (fun f n ↦ poissonSwitchBridgeStandardSineCoordinate n f) = Z from rfl,Measure.map_map hW hZ]
  congr 1
  funext f
  change unitIntervalPathEnergy (c • f) = W (Z f)
  rw [unitIntervalPathEnergy_smul,hC]
  exact (poissonSwitchBridgeWeightedSquareSeries_standardSineCoordinates f (by positivity)).symm

end NHBandPoisson.PlanarPoissonSample
