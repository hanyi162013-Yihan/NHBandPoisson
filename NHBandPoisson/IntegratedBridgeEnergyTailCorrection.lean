module

public import NHBandPoisson.IntegratedShiftedTailQuartic
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedTail
public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredFourthMoment
public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderExponentialBound

/-! Comparing the two averaged quartic expansions isolates the
differences of the second through fourth central moments in L¹. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2500000 in
theorem integrable_and_integral_abs_bridgeEnergy_tail_correction
    (N : ℕ) (R : ProbabilityMeasure ℝ)
    {g D H J : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hJ : ∀ t, HasDerivAt H (J t) t) (hJC : Continuous J) (hJL : IntegrableTranslationBound J L)
    (hTail : ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
      (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
      ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u)
    {V' C' W' : ℝ} :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let m := poissonSwitchBridgeEnergyOmittedMean N
    let Y (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f-m
    let Y' (y : ℝ) := y-m
    let ν := (R : Measure ℝ)
    let V := poissonSwitchBridgeEnergyOmittedVariance N
    let C := 8*poissonSwitchBridgeSineVariancePowerTail 3 N
    let W := 3*V^2+48*poissonSwitchBridgeSineVariancePowerTail 4 N
    let c := (4/Real.pi)⁻¹
    let F (t : ℝ) :=
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi (c*(t+m))) -
      (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi (c*(t+m)))+
      (V-V')*D t/2-(C-C')*H t/6+(W-W')*J t/24
    Integrable (fun y ↦ (Y' y)^4) ν → Integrable (fun y ↦ |Y' y|^5) ν →
    (∫ y, Y' y ∂ν) = 0 → (∫ y, (Y' y)^2 ∂ν) = V' →
    (∫ y, (Y' y)^3 ∂ν) = C' → (∫ y, (Y' y)^4 ∂ν) = W' →
    Integrable F ∧ (∫ t, |F t|) ≤ L*((∫ f, |Y f|^5 ∂μ)+(∫ y, |Y' y|^5 ∂ν)) := by
  intro μ m Y Y' ν V C W c F hY'₄ hY'₅ hM' hV' hC' hW'
  let X := poissonSwitchBridgeEnergyPartialSum N
  let Z (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f-X f
  let A := μ.map X
  have hc : 0 < c := by unfold c; positivity
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hZ : Measurable Z := continuous_unitIntervalPathEnergy.measurable.sub hX
  have hY : Measurable Y := hZ.sub_const m
  have hY' : Measurable Y' := measurable_id.sub_const m
  have hA : IsProbabilityMeasure A :=
    ⟨by unfold A; rw [Measure.map_apply hX MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have hm : (∫ f, Z f ∂μ) = m := integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N
  obtain ⟨hZ₂,hVar⟩ := memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N
  have hM'₀ : (∫ f, Y f ∂μ) = 0 := by
    change (∫ f, Z f-m ∂μ) = 0
    rw [integral_sub (hZ₂.integrable (by norm_num)) (integrable_const m),hm]
    simp
  have hV₀ : (∫ f, (Y f)^2 ∂μ) = V := by
    change (∫ f, (Z f-m)^2 ∂μ) = V
    rw [← hm,← variance_eq_integral hZ.aemeasurable,hVar]
  have hC₀ : (∫ f, (Y f)^3 ∂μ) = C := integral_cube_poissonSwitchBridgeEnergy_centered_remainder N
  have hW₀ : (∫ f, (Y f)^4 ∂μ) = W := integral_fourth_poissonSwitchBridgeEnergy_centered_remainder N
  have hY₄ := (integrable_and_integral_fourth_poissonSwitchBridgeEnergy_centered_remainder_le N).1
  have hY₅ := (integrable_and_abs_fifth_poissonSwitchBridgeEnergy_remainders_le N).1
  obtain ⟨hL₁,hB₁⟩ := integrable_and_integral_abs_shifted_tail_sub_quartic_le hL hD hH hJ hJC
    hJL hTail hY hY₄ hY₅ hM'₀ hV₀ hC₀ hW₀
  obtain ⟨hL₂,hB₂⟩ := integrable_and_integral_abs_shifted_tail_sub_quartic_le hL hD hH hJ hJC
    hJL hTail hY' hY'₄ hY'₅ hM' hV' hC' hW'
  let G (t : ℝ) := (∫ f, A.real (Ioi (t-Y f)) ∂μ)-(A.real (Ioi t)-V*D t/2+C*H t/6-W*J t/24)
  let H' (t : ℝ) := (∫ y, A.real (Ioi (t-Y' y)) ∂ν)-(A.real (Ioi t)-V'*D t/2+C'*H t/6-W'*J t/24)
  have hEq (t : ℝ) : F t = G t-H' t := by
    let x := c*(t+m)
    have hArg : x/c = t+m := by unfold x; rw [mul_comm c,mul_div_cancel_right₀ _ hc.ne']
    have he (y : ℝ) : x/c-y = t-(y-m) := by rw [hArg]; ring
    obtain ⟨hP,hQ⟩ := measureReal_switchBridgeEnergyWithRemainder_pair_eq_shifted_integrals N R x
    change (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) =
      ∫ f, A.real (Ioi (x/c-Z f)) ∂μ at hP
    change (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi x) =
      ∫ y, A.real (Ioi (x/c-y)) ∂ν at hQ
    simp_rw [he] at hP hQ
    change (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
      (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi x) +
      (V-V')*D t/2-(C-C')*H t/6+(W-W')*J t/24 = _
    rw [hP,hQ]
    unfold G H' Y Y' Z
    ring
  have hG : Integrable G := hL₁
  have hH' : Integrable H' := hL₂
  refine ⟨(hG.sub hH').congr (ae_of_all _ fun t ↦ (hEq t).symm),?_⟩
  simp_rw [hEq]
  calc
    _ ≤ ∫ t, |G t|+|H' t| := integral_mono (hG.sub hH').abs (hG.abs.add hH'.abs) fun _ ↦ abs_sub _ _
    _ = (∫ t, |G t|)+(∫ t, |H' t|) := integral_add hG.abs hH'.abs
    _ ≤ L*(∫ f, |Y f|^5 ∂μ)+L*(∫ y, |Y' y|^5 ∂ν) := add_le_add hB₁ hB₂
    _ = _ := by ring

end NHBandPoisson.PlanarPoissonSample
