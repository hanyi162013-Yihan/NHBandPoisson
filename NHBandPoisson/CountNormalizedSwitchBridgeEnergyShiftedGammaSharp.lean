module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaTail
public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumThirdDerivative
public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderExponentialBound
public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderFourthDifference
public import NHBandPoisson.ShiftedTailQuarticExpansion

/-! The fourth central moment difference determines the leading threshold
error. The integrated fifth powers give a smaller remainder. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2500000 in
theorem abs_shiftedGamma_tail_quartic_correction (N : ℕ)
    {g D H J : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ t, HasDerivAt g (D t) t) (hH : ∀ t, HasDerivAt D (H t) t)
    (hJ : ∀ t, HasDerivAt H (J t) t) (hLip : ∀ s t, |J s-J t| ≤ K*|s-t|)
    (hTail : ∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
      (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi s) -
      ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        (poissonSwitchBridgeEnergyPartialSum N)).real (Ioi t) = ∫ u in s..t, g u) (x : ℝ) :
    let t := x/(4/Real.pi)⁻¹-poissonSwitchBridgeEnergyOmittedMean N
    |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
      (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ).real (Ioi x) +
      poissonSwitchBridgeEnergyRemainderFourthDifference N*J t/24| ≤
      (2*K*(240*Real.exp 1)*4^5)*(Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N))^5 := by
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
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hZ : Measurable Z := continuous_unitIntervalPathEnergy.measurable.sub hX
  have hY : Measurable Y := hZ.sub_const m
  have hY' : Measurable Y' := measurable_id.sub_const m
  have hA : IsProbabilityMeasure A :=
    ⟨by unfold A; rw [Measure.map_apply hX MeasurableSet.univ,preimage_univ,measure_univ]⟩
  let s := x/c
  let t := s-m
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
  obtain ⟨hY₄,_⟩ := integrable_and_integral_fourth_poissonSwitchBridgeEnergy_centered_remainder_le N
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
  obtain ⟨hY₅,hYB,hY'₅,hY'B⟩ := integrable_and_abs_fifth_poissonSwitchBridgeEnergy_remainders_le N
  let U := ∫ f, (Y f)^4 ∂μ
  let U' := ∫ y, (Y' y)^4 ∂ν
  let Δ := poissonSwitchBridgeEnergyRemainderFourthDifference N
  have hΔ : U-U' = Δ := integral_fourth_poissonSwitchBridgeEnergy_remainder_sub_shiftedGamma N
  have hb := abs_integral_shifted_tail_sub_quartic_le hK hD hH hJ hLip hTail hY hY₄ hY₅ hm₀ hV₂ hW₃
    (show (∫ f, (Y f)^4 ∂μ) = U from rfl) t
  have hb' := abs_integral_shifted_tail_sub_quartic_le hK hD hH hJ hLip hTail hY' hY'₄ hY'₅ hm₀' hV₂' hW₃'
    (show (∫ y, (Y' y)^4 ∂ν) = U' from rfl) t
  obtain ⟨hQ,hP⟩ := measureReal_switchBridgeEnergyWithRemainder_pair_eq_shifted_integrals N R x
  change |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
    (poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N R : Measure ℝ).real (Ioi x)+Δ*J t/24| ≤ _
  rw [hQ,hP]
  have he (y : ℝ) : s-y = t-(y-m) := by unfold t; ring
  change |(∫ f, A.real (Ioi (s-Z f)) ∂μ)-(∫ y, A.real (Ioi (s-y)) ∂ν)+Δ*J t/24| ≤ _
  simp_rw [he]
  let T := A.real (Ioi t)-V*D t/2+W*H t/6
  let P := ∫ f, A.real (Ioi (t-Y f)) ∂μ
  let Q := ∫ y, A.real (Ioi (t-Y' y)) ∂ν
  have hB (x : ℝ) : (4*x)^5 = (4:ℝ)^5*x^5 := by ring
  rw [hB] at hYB hY'B
  change |P-Q+Δ*J t/24| ≤ (2*K*(240*Real.exp 1)*4^5)*(Real.sqrt V)^5
  have hEq : P-Q+Δ*J t/24 = (P-(T-U*J t/24))-(Q-(T-U'*J t/24)) := by rw [← hΔ]; ring
  rw [hEq]
  calc
    _ ≤ |P-(T-U*J t/24)|+|Q-(T-U'*J t/24)| := abs_sub _ _
    _ ≤ K*((240*Real.exp 1)*(4^5*(Real.sqrt V)^5))+
        K*((240*Real.exp 1)*(4^5*(Real.sqrt V)^5)) :=
      add_le_add (hb.trans (mul_le_mul_of_nonneg_left hYB hK))
        (hb'.trans (mul_le_mul_of_nonneg_left hY'B hK))
    _ = _ := by ring

set_option maxHeartbeats 2500000 in
theorem exists_shiftedGamma_tail_quartic_correction :
    ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧ ∀ N : ℕ, 10 ≤ N →
      ∃ J : ℝ → ℝ, (∀ t, |J t| ≤ M) ∧ ∀ x : ℝ,
        let t := x/(4/Real.pi)⁻¹-poissonSwitchBridgeEnergyOmittedMean N
        |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
          (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ).real (Ioi x) +
          poissonSwitchBridgeEnergyRemainderFourthDifference N*J t/24| ≤
          K*(Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N))^5 := by
  obtain ⟨M,K,hM,hK,hDensity⟩ := exists_thrice_smooth_density_poissonSwitchBridgeEnergyPartialSum
  refine ⟨M,2*K*(240*Real.exp 1)*4^5,hM,by positivity,fun N hN ↦ ?_⟩
  obtain ⟨g,D,H,J,hD,hH,hJ,hJB,hLip,hTail⟩ := hDensity N hN
  exact ⟨J,hJB,abs_shiftedGamma_tail_quartic_correction N hK hD hH hJ hLip hTail⟩

theorem seventh_power_mul_sqrt_omittedVariance_pow_five_le {N : ℕ} (hn : 0 < N) :
    (N:ℝ)^7*(Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N))^5 ≤
      (Real.sqrt (2*(poissonSwitchVarianceRate/Real.pi^2)^2/3))^5/Real.sqrt (N:ℝ) := by
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let c := 2*(poissonSwitchVarianceRate/Real.pi^2)^2/3
  let n : ℝ := N
  have hV₀ : 0 ≤ V := poissonSwitchBridgeEnergyOmittedVariance_nonneg N
  have hc : 0 ≤ c := by unfold c; positivity
  have hn' : 0 < n := by unfold n; exact_mod_cast hn
  have hVar := (memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder_le hn).2
  rw [(memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder N).2] at hVar
  have hV : V ≤ c/n^3 := hVar.trans_eq (by unfold c n; rw [div_mul_eq_div_div])
  change n^7*(Real.sqrt V)^5 ≤ (Real.sqrt c)^5/Real.sqrt n
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have h1 : (n^7*(Real.sqrt V)^5)^2 = n^14*V^5 := by
    rw [mul_pow,← pow_mul,← pow_mul,show (5*2:ℕ)=2*5 by decide,pow_mul (Real.sqrt V) 2,
      Real.sq_sqrt hV₀]
  have h2 : ((Real.sqrt c)^5/Real.sqrt n)^2 = c^5/n := by
    rw [div_pow,← pow_mul,show (5*2:ℕ)=2*5 by decide,pow_mul (Real.sqrt c) 2,
      Real.sq_sqrt hc,Real.sq_sqrt hn'.le]
  rw [h1,h2]
  calc
    _ ≤ n^14*(c/n^3)^5 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hV₀ hV 5) (by positivity)
    _ = _ := by field_simp [hn'.ne']

theorem tendsto_seventh_power_mul_sqrt_omittedVariance_pow_five :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^7*(Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N))^5)
      atTop (𝓝 0) := by
  let c := 2*(poissonSwitchVarianceRate/Real.pi^2)^2/3
  have hInv : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hUp : Tendsto (fun N : ℕ ↦ (Real.sqrt c)^5/Real.sqrt (N:ℝ)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,Real.sqrt_inv,← div_eq_mul_inv,mul_zero] using
      hInv.sqrt.const_mul ((Real.sqrt c)^5)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
    (Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
  exact seventh_power_mul_sqrt_omittedVariance_pow_five_le hn

theorem exists_abs_measureReal_switchBridgeEnergy_shiftedGamma_tail_seventh_power :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 10 ≤ N → ∀ x : ℝ,
      |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
        (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ).real (Ioi x)| ≤
        C/(N:ℝ)^7 := by
  obtain ⟨M,K,hM,hK,hBound⟩ := exists_shiftedGamma_tail_quartic_correction
  let Δ := poissonSwitchBridgeEnergyRemainderFourthDifference
  let A := 192*(poissonSwitchVarianceRate/Real.pi^2)^4/175
  have hA : 0 ≤ A := by unfold A; positivity
  have hΔ := tendsto_seventh_power_mul_poissonSwitchBridgeEnergyRemainderFourthDifference.abs
  rw [abs_of_nonneg hA] at hΔ
  have hE : ∀ᶠ N : ℕ in atTop, (N:ℝ)^7*|Δ N| ≤ A+1 ∧
      (N:ℝ)^7*(Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N))^5 ≤ 1 := by
    filter_upwards [hΔ.eventually (gt_mem_nhds (show A<A+1 by linarith)),
      tendsto_seventh_power_mul_sqrt_omittedVariance_pow_five.eventually
        (gt_mem_nhds (show (0:ℝ)<1 by norm_num))] with N h₁ h₂
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)^7)] at h₁
    exact ⟨h₁.le,h₂.le⟩
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hE
  let C := max ((n₀:ℝ)^7) (K+(A+1)*M/24)
  refine ⟨C,(by positivity : 0 ≤ (n₀:ℝ)^7).trans (le_max_left _ _),fun N hn x ↦ ?_⟩
  let P := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x)
  let Q := (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ).real (Ioi x)
  have hN : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  change |P-Q| ≤ C/(N:ℝ)^7
  apply (le_div_iff₀ (pow_pos hN 7)).mpr
  rcases le_or_gt n₀ N with hL | hL
  · obtain ⟨J,hJB,hTail⟩ := hBound N hn
    let t := x/(4/Real.pi)⁻¹-poissonSwitchBridgeEnergyOmittedMean N
    let V := poissonSwitchBridgeEnergyOmittedVariance N
    have hT : |P-Q+Δ N*J t/24| ≤ K*(Real.sqrt V)^5 := hTail x
    have hB : |P-Q| ≤ K*(Real.sqrt V)^5+(|Δ N| *M/24) := by
      have hS := abs_sub (P-Q+Δ N*J t/24) (Δ N*J t/24)
      rw [add_sub_cancel_right,abs_div,abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (24:ℝ))] at hS
      exact hS.trans (add_le_add hT
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hJB t) (abs_nonneg _)) (by norm_num)))
    obtain ⟨he₁,he₂⟩ := hn₀ N hL
    calc
      _ ≤ (K*(Real.sqrt V)^5+|Δ N| *M/24)*(N:ℝ)^7 :=
        mul_le_mul_of_nonneg_right hB (pow_nonneg hN.le _)
      _ = K*((N:ℝ)^7*(Real.sqrt V)^5)+((N:ℝ)^7*|Δ N|)*M/24 := by ring
      _ ≤ K*1+(A+1)*M/24 := add_le_add (mul_le_mul_of_nonneg_left he₂ hK)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he₁ hM) (by norm_num))
      _ ≤ C := by rw [mul_one]; exact le_max_right _ _
  · have hP : P ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hQ : Q ≤ 1 := (measureReal_mono (subset_univ _)).trans_eq probReal_univ
    have hp : 0 ≤ P := ENNReal.toReal_nonneg
    have hq : 0 ≤ Q := ENNReal.toReal_nonneg
    have hPQ : |P-Q| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    exact (mul_le_mul_of_nonneg_right hPQ (pow_nonneg hN.le 7)).trans
      ((one_mul _).le.trans ((pow_le_pow_left₀ hN.le (by exact_mod_cast hL.le) 7).trans (le_max_left _ _)))

end NHBandPoisson.PlanarPoissonSample
