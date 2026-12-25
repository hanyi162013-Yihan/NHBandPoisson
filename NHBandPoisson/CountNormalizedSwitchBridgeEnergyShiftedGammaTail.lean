module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedTail
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaMoments
public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumSecondDerivative
public import NHBandPoisson.ShiftedTailMatchingCubicMoments

/-! Matching the first three ordinary moments cancels the cubic tail expansion
and gives a uniform sixth-power error for the shifted gamma law. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2500000 in
theorem exists_abs_measureReal_switchBridgeEnergy_shiftedGamma_tail_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 8 ≤ N → ∀ x : ℝ,
      |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
        (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ).real (Ioi x)| ≤
        C * (poissonSwitchBridgeEnergyOmittedVariance N)^2 := by
  obtain ⟨K,hK,hDensity⟩ := exists_twice_smooth_density_poissonSwitchBridgeEnergyPartialSum
  let K₄ := poissonSwitchBridgeEnergyRemainderFourthMomentBound
  have hK₄ : 0 ≤ K₄ := (by norm_num : (0:ℝ) ≤ 12).trans (le_max_left _ _)
  refine ⟨K*(K₄+15),by positivity,fun N hN x ↦ ?_⟩
  let Ω := C(unitInterval, ℝ)
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure Ω)
  let R := poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N
  let ν := (R : Measure ℝ)
  let c := (4/Real.pi)⁻¹
  let X := poissonSwitchBridgeEnergyPartialSum N
  let E := unitIntervalPathEnergy
  let Z (f : Ω) := E f-X f
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let W := 8*poissonSwitchBridgeSineVariancePowerTail 3 N
  let Y (f : Ω) := Z f-m
  let Y' (y : ℝ) := y-m
  let A := μ.map X
  let s := x/c
  let t := s-m
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hZ : Measurable Z := continuous_unitIntervalPathEnergy.measurable.sub hX
  have hY : Measurable Y := hZ.sub_const m
  have hY' : Measurable Y' := measurable_id.sub_const m
  have hA : IsProbabilityMeasure A :=
    ⟨by unfold A; rw [Measure.map_apply hX MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨g,D,H,hD,hH,hLip,hTail⟩ := hDensity N hN
  have hm : (∫ f, Z f ∂μ) = m := integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N
  obtain ⟨hZ₂,hV⟩ := memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N
  have hm₀ : (∫ f, Y f ∂μ) = 0 := by
    unfold Y
    rw [integral_sub (hZ₂.integrable (by norm_num)) (integrable_const m),hm]
    simp
  have hV₂ : (∫ f, (Y f)^2 ∂μ) = V := by
    unfold Y
    rw [← hm,← variance_eq_integral hZ.aemeasurable,hV]
  have hW₃ : (∫ f, (Y f)^3 ∂μ) = W :=
    integral_cube_poissonSwitchBridgeEnergy_centered_remainder N
  obtain ⟨hY₄,hYB⟩ := integrable_and_integral_fourth_poissonSwitchBridgeEnergy_centered_remainder_le N
  obtain ⟨hm',hV₂',hW₃',_⟩ := poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_moments N
  have hY'I : Integrable Y' ν := by
    simpa only [pow_one] using
      integrable_poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_centered_pow N 1
  have hm₀' : (∫ y, Y' y ∂ν) = 0 := by
    have he : (fun y : ℝ ↦ y) = fun y ↦ Y' y+m := by funext y; unfold Y'; ring
    have hi : Integrable (fun y : ℝ ↦ y) ν := by
      rw [he]
      exact hY'I.add (integrable_const m)
    unfold Y'
    change (∫ y, y-m ∂ν) = 0
    rw [integral_sub hi (integrable_const m),hm']
    simp [m]
  have hY'₄ := integrable_poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_centered_pow N 4
  have hY'B := integral_shiftedGamma_remainder_centered_fourth_le N
  have hb := abs_integral_shifted_tail_sub_cubic_le hK hD hH hLip hTail hY hY₄ hm₀ hV₂ hW₃ t
  have hb' := abs_integral_shifted_tail_sub_cubic_le hK hD hH hLip hTail hY' hY'₄ hm₀' hV₂' hW₃' t
  obtain ⟨hQ,hP⟩ := measureReal_switchBridgeEnergyWithRemainder_pair_eq_shifted_integrals N R x
  change |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
    (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi x)| ≤ _
  rw [hQ,hP]
  have he (y : ℝ) : s-y = t-(y-m) := by unfold t; ring
  change |(∫ f, A.real (Ioi (s-Z f)) ∂μ)-(∫ y, A.real (Ioi (s-y)) ∂ν)| ≤ _
  simp_rw [he]
  let T := A.real (Ioi t)-V*D t/2+W*H t/6
  let P := ∫ f, A.real (Ioi (t-Y f)) ∂μ
  let Q := ∫ y, A.real (Ioi (t-Y' y)) ∂ν
  change |P-Q| ≤ K*(K₄+15)*V^2
  calc
    _ ≤ |P-T|+|Q-T| := by rw [abs_sub_comm Q T]; exact abs_sub_le _ _ _
    _ ≤ K*(K₄*V^2)+K*(15*V^2) :=
      add_le_add (hb.trans (mul_le_mul_of_nonneg_left hYB hK))
        (hb'.trans (mul_le_mul_of_nonneg_left hY'B hK))
    _ = _ := by ring

theorem exists_abs_measureReal_switchBridgeEnergy_shiftedGamma_tail_sixth_power :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 8 ≤ N → ∀ x : ℝ,
      |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
        (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ).real (Ioi x)| ≤
        C/(N:ℝ)^6 := by
  obtain ⟨K,hK,hBound⟩ := exists_abs_measureReal_switchBridgeEnergy_shiftedGamma_tail_bound
  let c := 2*(poissonSwitchVarianceRate/Real.pi^2)^2/3
  have hc : 0 ≤ c := by unfold c; positivity
  refine ⟨K*c^2,by positivity,fun N hN x ↦ ?_⟩
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  have hn : 0 < N := by omega
  have hVar := (memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder_le hn).2
  rw [(memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N).2] at hVar
  have hV : V ≤ c/(N:ℝ)^3 := hVar.trans_eq (by unfold c; rw [div_mul_eq_div_div])
  calc
    _ ≤ K*V^2 := hBound N hN x
    _ ≤ K*(c/(N:ℝ)^3)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (poissonSwitchBridgeEnergyOmittedVariance_nonneg N) hV 2) hK
    _ = _ := by rw [div_pow,← pow_mul,mul_div_assoc]

end NHBandPoisson.PlanarPoissonSample
