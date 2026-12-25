module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaSharp
public import NHBandPoisson.PoissonSwitchBridgeEnergyGaussianTailCorrections
public import NHBandPoisson.ScaledShiftedDerivativeLimit

/-! The signed difference of normalized tails has a uniform
seventh-power limit given by the third derivative of the density. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2500000 in
theorem exists_tendstoUniformly_compensated_energy_tail_profiles :
    ∃ g D H J : ℝ → ℝ,
      (∀ t, HasDerivAt g (D t) t) ∧
      (∀ t, HasDerivAt D (H t) t) ∧
      (∀ t, HasDerivAt H (J t) t) ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      (∃ M : ℝ, ∀ t, |D t| ≤ M ∧ |H t| ≤ M ∧ |J t| ≤ M) ∧
      TendstoUniformly (fun (N : ℕ) (x : ℝ) ↦ (N:ℝ)^3*
        ((poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
          (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ).real (Ioi x)))
        (fun x ↦ -((poissonSwitchVarianceRate/Real.pi^2)^2/3)*D (x/(4/Real.pi)⁻¹)) atTop ∧
      TendstoUniformly (fun (N : ℕ) (x : ℝ) ↦ (N:ℝ)^5*
        ((poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
          (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ).real (Ioi x)))
        (fun x ↦ (4*(poissonSwitchVarianceRate/Real.pi^2)^3/15)*H (x/(4/Real.pi)⁻¹)) atTop ∧
      TendstoUniformly (fun (N : ℕ) (x : ℝ) ↦ (N:ℝ)^7*
        ((poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
          (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ).real (Ioi x)))
        (fun x ↦ -(8*(poissonSwitchVarianceRate/Real.pi^2)^4/175)*J (x/(4/Real.pi)⁻¹)) atTop := by
  obtain ⟨M,K,hM,hK,g,D,H,J,hD,hH,hJ,hBound,hLip,hTail,hDensity⟩ :=
    exists_thrice_smooth_density_poissonSwitchBridgeEnergy_and_partialSums_with_bounds
  let a := poissonSwitchVarianceRate/Real.pi^2
  let m := poissonSwitchBridgeEnergyOmittedMean
  let V := poissonSwitchBridgeEnergyOmittedVariance
  let Δ := poissonSwitchBridgeEnergyRemainderFourthDifference
  let B := poissonSwitchBridgeEnergyRemainderFourthMomentBound
  let u (x : ℝ) := x/(4/Real.pi)⁻¹
  let E₃ (N : ℕ) := K*((B+1)/2)*V N*Real.sqrt (V N)
  let E₅ (N : ℕ) := K*(B+3)*(V N)^2
  let E₇ (N : ℕ) := (2*K*(240*Real.exp 1)*4^5)*(Real.sqrt (V N))^5
  let c₃ (N : ℕ) := -(V N)/2
  let c₅ (N : ℕ) := 4*poissonSwitchBridgeSineVariancePowerTail 3 N/3
  let c₇ (N : ℕ) := -(Δ N)/24
  have hm : Tendsto m atTop (𝓝 0) := tendsto_poissonSwitchBridgeEnergyOmittedMean
  have hm₀ : ∀ᶠ N in atTop, 0 ≤ m N := Eventually.of_forall fun N ↦ by
    unfold m
    rw [← integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N]
    exact integral_nonneg fun f ↦ sub_nonneg.mpr (poissonSwitchBridgeEnergyPartialSum_le N f)
  have hV : Tendsto (fun N : ℕ ↦ (N:ℝ)^3*V N) atTop (𝓝 (2*a^2/3)) :=
    tendsto_cube_mul_poissonSwitchBridgeEnergyOmittedVariance
  have hV₀ : Tendsto V atTop (𝓝 0) := tendsto_poissonSwitchBridgeEnergyOmittedVariance
  have hc₃ : Tendsto (fun N : ℕ ↦ (N:ℝ)^3*c₃ N) atTop (𝓝 (-(a^2/3))) := by
    have hh := hV.const_mul (-(1/2:ℝ))
    rw [show -(1/2:ℝ)*(2*a^2/3) = -(a^2/3) by ring] at hh
    refine hh.congr fun N ↦ ?_
    unfold c₃
    ring
  have hc₅ : Tendsto (fun N : ℕ ↦ (N:ℝ)^5*c₅ N) atTop (𝓝 (4*a^3/15)) := by
    have hh : Tendsto (fun N : ℕ ↦ (N:ℝ)^5*poissonSwitchBridgeSineVariancePowerTail 3 N)
        atTop (𝓝 (a^3/5)) := tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=3) (by decide)
    have h := hh.const_mul (4/3:ℝ)
    rw [show (4/3:ℝ)*(a^3/5) = 4*a^3/15 by ring] at h
    refine h.congr fun N ↦ ?_
    unfold c₅
    ring
  have hc₇ : Tendsto (fun N : ℕ ↦ (N:ℝ)^7*c₇ N) atTop (𝓝 (-(8*a^4/175))) := by
    have h := tendsto_seventh_power_mul_poissonSwitchBridgeEnergyRemainderFourthDifference.const_mul (-(1/24:ℝ))
    change Tendsto (fun N : ℕ ↦ (-(1/24:ℝ))*((N:ℝ)^7*Δ N)) atTop (𝓝 (-(1/24:ℝ)*(192*a^4/175))) at h
    rw [show -(1/24:ℝ)*(192*a^4/175) = -(8*a^4/175) by ring] at h
    refine h.congr fun N ↦ ?_
    unfold c₇
    ring
  have he₃ : Tendsto (fun N : ℕ ↦ (N:ℝ)^3*E₃ N) atTop (𝓝 0) := by
    have h := (hV.mul hV₀.sqrt).const_mul (K*((B+1)/2))
    simp only [Real.sqrt_zero,mul_zero] at h
    refine h.congr fun N ↦ ?_
    unfold E₃
    ring
  have he₅ : Tendsto (fun N : ℕ ↦ (N:ℝ)^5*E₅ N) atTop (𝓝 0) := by
    have hInv : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have h := ((hV.pow 2).mul hInv).const_mul (K*(B+3))
    simp only [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    unfold E₅
    field_simp [hn]
  have he₇ : Tendsto (fun N : ℕ ↦ (N:ℝ)^7*E₇ N) atTop (𝓝 0) := by
    have h := tendsto_seventh_power_mul_sqrt_omittedVariance_pow_five.const_mul (2*K*(240*Real.exp 1)*4^5)
    simp only [mul_zero] at h
    refine h.congr fun N ↦ ?_
    unfold E₇
    ring
  refine ⟨g,D,H,J,hD,hH,hJ,hTail,⟨M,hBound⟩,?_,?_,?_⟩
  · refine tendstoUniformly_scaled_of_shifted_derivative 3 (u := u) (c := c₃) (R := E₃)
      hM hK hm hm₀ hc₃ he₃ (fun s t ↦ (hLip s t).1) ?_
    filter_upwards [eventually_ge_atTop 10] with N hN
    obtain ⟨gN,DN,HN,JN,hDN,hHN,hJN,hBN,hLN,hTailN,hCmp⟩ := hDensity N hN
    refine ⟨DN,fun t ↦ (hBN t).1,fun t ↦ (hCmp t).1,fun x ↦ ?_⟩
    have h := abs_meanCorrected_tail_sub_quadratic_correction N hK hDN (fun s t ↦ (hLN s t).1) hTailN x
    convert h using 2
    unfold c₃
    ring
  · refine tendstoUniformly_scaled_of_shifted_derivative 5 (u := u) (c := c₅) (R := E₅)
      hM hK hm hm₀ hc₅ he₅ (fun s t ↦ (hLip s t).2.1) ?_
    filter_upwards [eventually_ge_atTop 10] with N hN
    obtain ⟨gN,DN,HN,JN,hDN,hHN,hJN,hBN,hLN,hTailN,hCmp⟩ := hDensity N hN
    exact ⟨HN,fun t ↦ (hBN t).2.1,fun t ↦ (hCmp t).2.1,
      abs_gaussianMatched_tail_sub_cubic_correction N hK hDN hHN (fun s t ↦ (hLN s t).2.1) hTailN⟩
  · refine tendstoUniformly_scaled_of_shifted_derivative 7 (u := u) (c := c₇) (R := E₇)
      hM hK hm hm₀ hc₇ he₇ (fun s t ↦ (hLip s t).2.2) ?_
    filter_upwards [eventually_ge_atTop 10] with N hN
    obtain ⟨gN,DN,HN,JN,hDN,hHN,hJN,hBN,hLN,hTailN,hCmp⟩ := hDensity N hN
    refine ⟨JN,fun t ↦ (hBN t).2.2,fun t ↦ (hCmp t).2.2,fun x ↦ ?_⟩
    have h := abs_shiftedGamma_tail_quartic_correction N hK hDN hHN hJN (fun s t ↦ (hLN s t).2.2) hTailN x
    convert h using 2
    unfold c₇
    ring

set_option maxHeartbeats 2500000 in
theorem exists_tendstoUniformly_seventh_power_mul_shiftedGamma_tail_difference :
    ∃ g D H J : ℝ → ℝ,
      (∀ t, HasDerivAt g (D t) t) ∧
      (∀ t, HasDerivAt D (H t) t) ∧
      (∀ t, HasDerivAt H (J t) t) ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      (∃ M : ℝ, ∀ t, |J t| ≤ M) ∧
      TendstoUniformly (fun (N : ℕ) (x : ℝ) ↦ (N:ℝ)^7*
        ((poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
          (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ).real (Ioi x)))
        (fun x ↦ -(8*(poissonSwitchVarianceRate/Real.pi^2)^4/175)*J (x/(4/Real.pi)⁻¹)) atTop := by
  obtain ⟨g,D,H,J,hD,hH,hJ,hTail,⟨M,hBound⟩,_,_,hGamma⟩ :=
    exists_tendstoUniformly_compensated_energy_tail_profiles
  exact ⟨g,D,H,J,hD,hH,hJ,hTail,⟨M,fun t ↦ (hBound t).2.2⟩,hGamma⟩

end NHBandPoisson.PlanarPoissonSample
