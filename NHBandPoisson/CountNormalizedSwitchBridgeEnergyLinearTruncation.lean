module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTruncatedLaw
public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumConcentration

/-! Conditional concentration and the expected omitted energy
give a uniform exceedance error at most one over the mode count. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBridgeEnergyDensityBound_eq :
    poissonSwitchBridgeEnergyDensityBound = Real.pi^2/poissonSwitchVarianceRate := by
  let s := poissonSwitchVarianceRate
  let p := Real.pi
  have hs : 0 < s := poissonSwitchVarianceRate_pos
  have hp : 0 < p := Real.pi_pos
  have hv (i : ℕ) : ((poissonSwitchBridgeSineVariance i).toNNReal:ℝ) =
      s/(p*((i:ℝ)+1))^2 := by
    rw [Real.coe_toNNReal _ (poissonSwitchBridgeSineVariance_pos i).le,
      poissonSwitchBridgeSineVariance,unitIntervalSineFrequency]
    push_cast
    rw [mul_comm ((i:ℝ)+1)]
  unfold poissonSwitchBridgeEnergyDensityBound gaussianPairSquaredNormDensityBound gaussianRealDensityUpperBound
  rw [hv,hv]
  push_cast
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_add,mul_one]
  let A := Real.sqrt (2*p*(s/p^2))
  let B := Real.sqrt (2*p*(s/(p*2)^2))
  change A⁻¹*B⁻¹*p = p^2/s
  have hA : 0 < A := Real.sqrt_pos_of_pos (by positivity)
  have hB : 0 < B := Real.sqrt_pos_of_pos (by positivity)
  have hA₂ : A^2 = 2*p*(s/p^2) := Real.sq_sqrt (by positivity)
  have hB₂ : B^2 = 2*p*(s/(p*2)^2) := Real.sq_sqrt (by positivity)
  have hAB : A*B = s/p := by
    apply (sq_eq_sq₀ (mul_pos hA hB).le (div_pos hs hp).le).mp
    rw [mul_pow,hA₂,hB₂]
    field_simp [hp.ne']
  rw [← mul_inv,hAB]
  field_simp [hs.ne',hp.ne']

theorem measure_poissonSwitchBrownianBridgeEnergy_Ioc_le
    (x : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    ((poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ)).map
      unitIntervalPathEnergy) (Ioc x (x+ε)) ≤
      ENNReal.ofReal (poissonSwitchBridgeEnergyDensityBound*ε) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let X := poissonSwitchBridgeEnergyPartialSum 2
  let Y (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f-X f
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum 2).measurable
  have hY : Measurable Y := continuous_unitIntervalPathEnergy.measurable.sub hX
  have hInd : IndepFun X Y μ := indepFun_poissonSwitchBridgeEnergyPartialSum_remainder 2
  have he : unitIntervalPathEnergy = fun f ↦ X f+Y f := by
    funext f
    dsimp [Y]
    ring
  rw [he]
  exact measure_map_add_Ioc_le_of_indepFun hX hY hInd
    (fun x _ h ↦ measure_poissonSwitchBridgeEnergyPartialSum_two_Ioc_le x h) x hε

set_option maxHeartbeats 1000000 in
theorem measureReal_poissonCountNormalizedSwitchBridgeEnergy_truncation_le_inv
    {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ)
    let QN := (poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw N:Measure ℝ)
    0 ≤ Q.real (Ioi x)-QN.real (Ioi x) ∧
      Q.real (Ioi x)-QN.real (Ioi x) ≤ (N:ℝ)⁻¹ := by
  intro Q QN
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let X := poissonSwitchBridgeEnergyPartialSum N
  let E := unitIntervalPathEnergy
  let Y (f : C(unitInterval, ℝ)) := E f-X f
  let c := (4/Real.pi)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hE : Measurable E := continuous_unitIntervalPathEnergy.measurable
  have hY : Measurable Y := hE.sub hX
  have hI : Integrable Y μ :=
    integrable_unitIntervalPathEnergy_and_integral_poissonSwitchBrownianBridgePathLaw.1.sub
      (integrable_and_integral_poissonSwitchBridgeEnergyPartialSum N).1
  have hY₀ (f : C(unitInterval, ℝ)) : 0 ≤ Y f :=
    sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le N f)
  have hInd : IndepFun X Y μ := indepFun_poissonSwitchBridgeEnergyPartialSum_remainder N
  have he : (fun f ↦ X f+Y f) = E := by
    funext f
    dsimp [Y]
    ring
  have hBound := measureReal_exceedance_sub_le_of_indepFun hX hY hInd
    poissonSwitchBridgeEnergyDensityBound_pos.le hY₀ hI
    (fun x _ h ↦ measure_poissonSwitchBridgeEnergyPartialSum_Ioc_le hN x h) (x/c)
  dsimp only at hBound
  rw [he] at hBound
  have hScale (F : C(unitInterval, ℝ) → ℝ) (hF : Measurable F) :
      (μ.map (fun f ↦ c*F f)).real (Ioi x) = (μ.map F).real (Ioi (x/c)) := by
    have hm : Measurable (fun f ↦ c*F f) := hF.const_mul c
    rw [measureReal_def,measureReal_def,Measure.map_apply hm measurableSet_Ioi,
      Measure.map_apply hF measurableSet_Ioi]
    congr 2
    ext f
    change x < c*F f ↔ x/c < F f
    rw [div_lt_iff₀ hc,mul_comm (F f)]
  have hQ : Q = μ.map (fun f ↦ c*E f) := congrArg ProbabilityMeasure.toMeasure
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
  have hQN : QN = μ.map (fun f ↦ c*X f) := rfl
  rw [hQ,hQN,hScale E hE,hScale X hX]
  refine ⟨hBound.1,hBound.2.trans ?_⟩
  have hMean := integral_poissonSwitchBridgeEnergy_truncation_le (show 0 < N by omega)
  calc
    _ ≤ poissonSwitchBridgeEnergyDensityBound*(poissonSwitchVarianceRate/(Real.pi^2*(N:ℝ))) :=
      mul_le_mul_of_nonneg_left hMean poissonSwitchBridgeEnergyDensityBound_pos.le
    _ = _ := by
      have hN₀ : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      rw [poissonSwitchBridgeEnergyDensityBound_eq]
      field_simp [Real.pi_ne_zero,poissonSwitchVarianceRate_pos.ne',hN₀]

end NHBandPoisson.PlanarPoissonSample
