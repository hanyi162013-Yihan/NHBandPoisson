module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyLogTail
public import NHBandPoisson.PoissonSwitchBridgeEnergyIndependentTail
public import NHBandPoisson.PoissonSwitchBridgeEnergyLeadingModeRemainderMoment
public import NHBandPoisson.GaussianSquareTailAsymptotic
public import NHBandPoisson.IndependentSumExponentialTail

/-! The first squared sine mode supplies the exponential rate and
the upper modes supply an exact factor of square root of two. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory NNReal

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2000000 in
theorem tendsto_scaled_tail_poissonSwitchBrownianBridgeEnergy :
    Tendsto (fun t : ℝ ↦ Real.sqrt t*Real.exp (poissonSwitchBridgeEnergyCriticalExponent*t)*
      ((poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).map unitIntervalPathEnergy).real (Ioi t))
      atTop (𝓝 (Real.sqrt (4*poissonSwitchBridgeSineVariance 0/Real.pi))) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let b := poissonSwitchBridgeEnergyCriticalExponent
  let V := poissonSwitchBridgeSineVariance 0
  let v := V.toNNReal
  let L := unitIntervalSineCoordinate 0
  let X := poissonSwitchBridgeEnergyPartialSum 1
  let Y := poissonSwitchBridgeEnergyLeadingModeRemainder
  have hV : 0 < V := poissonSwitchBridgeSineVariance_pos _
  have hv : 0 < v := Real.toNNReal_pos.mpr hV
  have hv₀ : (v:ℝ) = V := Real.coe_toNNReal _ hV.le
  have hb : 0 < b := poissonSwitchBridgeEnergyCriticalExponent_pos
  have hRate : gaussianSquareTailRate v = b := by
    unfold gaussianSquareTailRate b poissonSwitchBridgeEnergyCriticalExponent
    rw [hv₀]
    unfold V poissonSwitchBridgeSineVariance unitIntervalSineFrequency
    simp only [Nat.cast_zero,zero_add,one_mul]
    field_simp [Real.pi_ne_zero,poissonSwitchVarianceRate_pos.ne']
  have hL : Measurable (fun f ↦ L f) := L.continuous.measurable
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum 1).measurable
  have hY : Measurable Y :=
    (continuous_unitIntervalPathEnergy.sub (continuous_poissonSwitchBridgeEnergyPartialSum 1)).measurable
  have hY₀ (f : C(unitInterval, ℝ)) : 0 ≤ Y f :=
    sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le 1 f)
  have hInd : IndepFun X Y μ := indepFun_poissonSwitchBridgeEnergyPartialSum_remainder 1
  have hMapL : μ.map (fun f ↦ L f) = gaussianReal 0 v :=
    poissonSwitchBrownianBridgePathLaw_map_sineCoordinate 0
  have hMap : μ.map X = (gaussianReal 0 v).map (fun x : ℝ ↦ x^2) := by
    have he : X = (fun x : ℝ ↦ x^2) ∘ L := by
      funext f
      simp [X,L,poissonSwitchBridgeEnergyPartialSum]
    have hSq : Measurable (fun x : ℝ ↦ x^2) := measurable_id.pow_const 2
    rw [he,← Measure.map_map hSq hL,hMapL]
  have hI : Integrable (fun f ↦ Real.exp (3*b*Y f)) μ :=
    (integrable_and_integral_exp_mul_poissonSwitchBridgeEnergyLeadingModeRemainder
      (show 0 < 3*b by positivity) (show 3*b < 4*b by linarith)).1
  have hLimit := tendsto_gaussianSquare_scaled_tail hv
  rw [hRate,← hMap] at hLimit
  have hBound (t : ℝ) (ht : 0 < t) :
      Real.sqrt t*Real.exp (b*t)*(μ.map X).real (Ioi t) ≤ gaussianSquareTailConstant v := by
    rw [← hRate,hMap]
    exact gaussianSquare_scaled_tail_le hv ht
  have h := tendsto_scaled_tail_add_of_indepFun hX hY hInd hb (Real.sqrt_nonneg _) hY₀ hI hBound hLimit
  have he : (fun f ↦ X f+Y f) = unitIntervalPathEnergy := by
    funext f
    dsimp [Y,poissonSwitchBridgeEnergyLeadingModeRemainder,X]
    ring
  rw [he,show (∫ f, Real.exp (b*Y f) ∂μ) = Real.sqrt 2 from
    integral_exp_critical_mul_poissonSwitchBridgeEnergyLeadingModeRemainder] at h
  have hC : gaussianSquareTailConstant v*Real.sqrt 2 = Real.sqrt (4*V/Real.pi) := by
    unfold gaussianSquareTailConstant
    rw [hv₀,← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  rwa [hC] at h

theorem tendsto_scaled_tail_poissonCountNormalizedSwitchBridgeEnergyLimitLaw :
    Tendsto (fun t : ℝ ↦ Real.sqrt t*Real.exp (poissonCountNormalizedSwitchBridgeEnergyCriticalExponent*t)*
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t))
      atTop (𝓝 (Real.sqrt (poissonSwitchBridgeSineVariance 0))) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let intensity := 4/Real.pi
  let V := poissonSwitchBridgeSineVariance 0
  let b := poissonSwitchBridgeEnergyCriticalExponent
  let β := poissonCountNormalizedSwitchBridgeEnergyCriticalExponent
  let E := unitIntervalPathEnergy
  let S (f : C(unitInterval, ℝ)) := intensity⁻¹*E f
  have hc : 0 < intensity := by unfold intensity; positivity
  have hC : 0 < Real.sqrt intensity := Real.sqrt_pos_of_pos hc
  have hE : Measurable E := continuous_unitIntervalPathEnergy.measurable
  have hS : Measurable S := hE.const_mul _
  have hβ : β = b*intensity := rfl
  have hQ (t : ℝ) :
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi t) =
        (μ.map E).real (Ioi (intensity*t)) := by
    have hMap : (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ) = μ.map S :=
      congrArg ProbabilityMeasure.toMeasure poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
    rw [hMap,measureReal_def,measureReal_def,Measure.map_apply hE measurableSet_Ioi,
      Measure.map_apply hS measurableSet_Ioi]
    congr 2
    ext f
    change t < intensity⁻¹*E f ↔ intensity*t < E f
    rw [inv_mul_eq_div,lt_div_iff₀ hc,mul_comm t intensity]
  have hAt : Tendsto (fun t : ℝ ↦ intensity*t) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  have h := (tendsto_scaled_tail_poissonSwitchBrownianBridgeEnergy.comp hAt).const_mul (Real.sqrt intensity)⁻¹
  have hConst : (Real.sqrt intensity)⁻¹*Real.sqrt (4*V/Real.pi) = Real.sqrt V := by
    rw [show 4*V/Real.pi = intensity*V by unfold intensity; ring,
      Real.sqrt_mul hc.le,← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]
  rw [hConst] at h
  refine h.congr fun t ↦ ?_
  change (Real.sqrt intensity)⁻¹*(Real.sqrt (intensity*t)*Real.exp (b*(intensity*t))*
      (μ.map E).real (Ioi (intensity*t))) = _
  rw [hQ,Real.sqrt_mul hc.le,← mul_assoc b intensity t,← hβ]
  calc
    _ = ((Real.sqrt intensity)⁻¹*Real.sqrt intensity)*
        (Real.sqrt t*Real.exp (β*t)*(μ.map E).real (Ioi (intensity*t))) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hC.ne',one_mul]

end NHBandPoisson.PlanarPoissonSample
