module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyExponentialMoment
public import NHBandPoisson.GaussianPositiveIntervalLowerBound

/-! The largest sine mode supplies an explicit lower bound for
large exceedance probabilities of the normalized bridge energy. -/

@[expose] public noncomputable section

open Function MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory NNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonCountNormalizedSwitchBridgeEnergyCriticalExponent_eq_leadingMode :
    poissonCountNormalizedSwitchBridgeEnergyCriticalExponent =
      (4/Real.pi)/(2*poissonSwitchBridgeSineVariance 0) := by
  unfold poissonCountNormalizedSwitchBridgeEnergyCriticalExponent poissonSwitchBridgeEnergyCriticalExponent
    poissonSwitchBridgeSineVariance unitIntervalSineFrequency
  simp only [Nat.cast_zero,zero_add,one_mul]
  field_simp [Real.pi_ne_zero,poissonSwitchVarianceRate_pos.ne']

theorem gaussianPDFReal_le_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Ioi
    {t : ℝ} (ht : 0 ≤ t) :
    gaussianPDFReal 0 (poissonSwitchBridgeSineVariance 0).toNNReal (Real.sqrt ((4/Real.pi)*t)+2) ≤
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let c := 4/Real.pi
  have hc : 0 < c := by unfold c; positivity
  let r := Real.sqrt (c*t)
  let v := (poissonSwitchBridgeSineVariance 0).toNNReal
  let L := unitIntervalSineCoordinate 0
  let S (f : C(unitInterval, ℝ)) := c⁻¹*unitIntervalPathEnergy f
  let I := Icc (r+1) (r+2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr₂ : r^2 = c*t := Real.sq_sqrt (mul_nonneg hc.le ht)
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (poissonSwitchBridgeSineVariance_pos 0)).ne'
  have hS : Measurable S := continuous_unitIntervalPathEnergy.measurable.const_mul _
  have hL : Measurable (fun f ↦ L f) := L.continuous.measurable
  have hMap : μ.map (fun f ↦ L f) = gaussianReal 0 v :=
    poissonSwitchBrownianBridgePathLaw_map_sineCoordinate 0
  have hScaled : (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ) = μ.map S :=
    congrArg ProbabilityMeasure.toMeasure poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
  have hSub : (fun f ↦ L f) ⁻¹' I ⊆ S ⁻¹' Ioi t := by
    intro f hf
    have hf' : r+1 ≤ L f := (show L f ∈ I from hf).1
    have hL₂ : r^2 < (L f)^2 :=
      (sq_lt_sq₀ hr (show 0 ≤ L f by linarith)).mpr (by linarith)
    have hE : (L f)^2 ≤ unitIntervalPathEnergy f := by
      simpa [poissonSwitchBridgeEnergyPartialSum,L] using poissonSwitchBridgeEnergyPartialSum_le 1 f
    change t < c⁻¹*unitIntervalPathEnergy f
    rw [inv_mul_eq_div,lt_div_iff₀ hc,mul_comm t c,← hr₂]
    exact hL₂.trans_le hE
  have hProb : (gaussianReal 0 v).real I ≤
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t) := by
    rw [← hMap,hScaled,measureReal_def,measureReal_def,Measure.map_apply hL measurableSet_Icc,
      Measure.map_apply hS measurableSet_Ioi]
    exact measureReal_mono hSub
  have hLow := gaussianReal_zero_Icc_lower_bound hv (show 0 ≤ r+1 by linarith) (show r+1 ≤ r+2 by linarith)
  rw [show r+2-(r+1) = 1 by ring,mul_one] at hLow
  exact hLow.trans hProb

end NHBandPoisson.PlanarPoissonSample
