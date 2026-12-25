module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedTail
public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredCubicMoment
public import NHBandPoisson.ShiftedTailMatchingCubicMoments
public import NHBandPoisson.GaussianRealCenteredOrdinaryMoments

/-! The first omitted term in each Gaussian reference is a variance or
third-moment correction multiplied by the corresponding density derivative. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2500000 in
theorem abs_meanCorrected_tail_sub_quadratic_correction (N : ℕ)
    {g D : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ t, HasDerivAt g (D t) t)
    (hL : ∀ s t, |D s-D t| ≤ K*|s-t|)
    (hTail : ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
      (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
      ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u) (x : ℝ) :
    let m := poissonSwitchBridgeEnergyOmittedMean N
    let V := poissonSwitchBridgeEnergyOmittedVariance N
    let t := x/(4/Real.pi)⁻¹-m
    |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
      (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ).real (Ioi x) +
      V*D t/2| ≤ K*((poissonSwitchBridgeEnergyRemainderFourthMomentBound+1)/2)*V*Real.sqrt V := by
  intro m V t
  let Ω := C(unitInterval, ℝ)
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure Ω)
  let X := poissonSwitchBridgeEnergyPartialSum N
  let E := unitIntervalPathEnergy
  let Y (f : Ω) := E f-X f
  let A := μ.map X
  let s := x/(4/Real.pi)⁻¹
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hY : Measurable Y := continuous_unitIntervalPathEnergy.measurable.sub hX
  have hA : IsProbabilityMeasure A :=
    ⟨by unfold A; rw [Measure.map_apply hX MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨hY₂,hVar⟩ := memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N
  have hm : (∫ f, Y f ∂μ) = m := integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N
  obtain ⟨hY₃,hYB⟩ := integrable_and_integral_abs_cube_poissonSwitchBridgeEnergy_centered_remainder_le N
  have hP : (μ.map E).real (Ioi s) = ∫ f, A.real (Ioi (s-Y f)) ∂μ := by
    have h := measureReal_map_add_Ioi_of_indepFun hX hY
      (indepFun_poissonSwitchBridgeEnergyPartialSum_remainder N) s
    have he : (fun f ↦ X f+Y f) = E := by funext f; unfold Y; ring
    rwa [he] at h
  rw [countNormalizedSwitchBridgeEnergyMeanCorrected_tailDifference_eq_unscaled N x]
  change |(μ.map E).real (Ioi s)-(μ.map X).real (Ioi t)+V*D t/2| ≤ _
  rw [hP]
  have h := abs_integral_shifted_tail_sub_quadratic_le hK hD hL hTail hY hY₂ hm hVar hY₃ s
  change |(∫ f, A.real (Ioi (s-Y f)) ∂μ)-(A.real (Ioi t)-V*D t/2)| ≤ _ at h
  have he : (∫ f, A.real (Ioi (s-Y f)) ∂μ)-(A.real (Ioi t)-V*D t/2) =
      (∫ f, A.real (Ioi (s-Y f)) ∂μ)-A.real (Ioi t)+V*D t/2 := by ring
  rw [he] at h
  exact (h.trans (mul_le_mul_of_nonneg_left hYB hK)).trans_eq (by ring)

set_option maxHeartbeats 2500000 in
theorem abs_gaussianMatched_tail_sub_cubic_correction (N : ℕ)
    {g D H : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hL : ∀ s t, |H s-H t| ≤ K*|s-t|)
    (hTail : ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
      (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
      ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u) (x : ℝ) :
    let t := x/(4/Real.pi)⁻¹-poissonSwitchBridgeEnergyOmittedMean N
    |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
      (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ).real (Ioi x) -
      (4*poissonSwitchBridgeSineVariancePowerTail 3 N/3)*H t| ≤
      K*(poissonSwitchBridgeEnergyRemainderFourthMomentBound+3)*(poissonSwitchBridgeEnergyOmittedVariance N)^2 := by
  intro t
  let Ω := C(unitInterval, ℝ)
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure Ω)
  let ν := (poissonSwitchBridgeEnergyGaussianRemainderLaw N : Measure ℝ)
  let X := poissonSwitchBridgeEnergyPartialSum N
  let Z (f : Ω) := unitIntervalPathEnergy f-X f
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let W := 8*poissonSwitchBridgeSineVariancePowerTail 3 N
  let Y (f : Ω) := Z f-m
  let Y' (y : ℝ) := y-m
  let A := μ.map X
  let s := x/(4/Real.pi)⁻¹
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hZ : Measurable Z := continuous_unitIntervalPathEnergy.measurable.sub hX
  have hY : Measurable Y := hZ.sub_const m
  have hY' : Measurable Y' := measurable_id.sub_const m
  have hA : IsProbabilityMeasure A :=
    ⟨by unfold A; rw [Measure.map_apply hX MeasurableSet.univ,preimage_univ,measure_univ]⟩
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
  obtain ⟨hY'₄,hm₀',hV₂',hW₃',hV₄'⟩ := gaussianReal_centered_ordinary_moments m V.toNNReal
  rw [Real.coe_toNNReal _ (poissonSwitchBridgeEnergyOmittedVariance_nonneg N)] at hV₂' hV₄'
  have hb := abs_integral_shifted_tail_sub_cubic_le hK hD hH hL hTail hY hY₄ hm₀ hV₂ hW₃ t
  have hb' := abs_integral_shifted_tail_sub_cubic_le hK hD hH hL hTail
    (μ := ν) (Y := Y') hY' hY'₄ hm₀' hV₂' hW₃' t
  obtain ⟨hP,hQ⟩ := measureReal_switchBridgeEnergy_momentMatched_pair_eq_shifted_integrals N x
  rw [hP,hQ]
  have he (y : ℝ) : s-y = t-(y-m) := by dsimp only [s,t,m]; ring
  change |(∫ f, A.real (Ioi (s-Z f)) ∂μ)-(∫ y, A.real (Ioi (s-y)) ∂ν)-
    (4*poissonSwitchBridgeSineVariancePowerTail 3 N/3)*H t| ≤ _
  simp_rw [he]
  let T := A.real (Ioi t)-V*D t/2
  let P := ∫ f, A.real (Ioi (t-Y f)) ∂μ
  let Q := ∫ y, A.real (Ioi (t-Y' y)) ∂ν
  have hEq : P-Q-(4*poissonSwitchBridgeSineVariancePowerTail 3 N/3)*H t =
      (P-(T+W*H t/6))-(Q-T) := by unfold W; ring
  change |P-Q-(4*poissonSwitchBridgeSineVariancePowerTail 3 N/3)*H t| ≤ _
  rw [hEq]
  have h' : |Q-T| ≤ K*(3*V^2) := by
    change (∫ x, (Y' x)^4 ∂ν) = 3*V^2 at hV₄'
    change |Q-(T+0*H t/6)| ≤ K*(∫ x, (Y' x)^4 ∂ν) at hb'
    simpa only [zero_mul,zero_div,add_zero,hV₄'] using hb'
  calc
    _ ≤ |P-(T+W*H t/6)|+|Q-T| := abs_sub _ _
    _ ≤ K*(poissonSwitchBridgeEnergyRemainderFourthMomentBound*V^2)+K*(3*V^2) :=
      add_le_add (hb.trans (mul_le_mul_of_nonneg_left hYB hK)) h'
    _ = _ := by ring

end NHBandPoisson.PlanarPoissonSample
