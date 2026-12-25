module

public import NHBandPoisson.BridgeEnergyIntegratedProfileCoefficients
public import NHBandPoisson.BridgeEnergyReferenceMomentBounds
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaSharp

/-! The signed scaled tail errors converge in L¹ to the same density
derivative profiles as in the threshold-uniform limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 4300000 in
theorem exists_tendsto_integral_abs_compensated_energy_tail_profiles :
    let c := (4/Real.pi)⁻¹
    let a := poissonSwitchVarianceRate/Real.pi^2
    let F (Q : ℕ → ProbabilityMeasure ℝ) (N : ℕ) (x : ℝ) :=
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
      (Q N : Measure ℝ).real (Ioi x)
    let F₃ := F poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw
    let F₅ := F poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw
    let F₇ := F poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw
    ∃ g D H J : ℝ → ℝ,
      (∀ x, HasDerivAt g (D x) x) ∧ (∀ x, HasDerivAt D (H x) x) ∧
      (∀ x, HasDerivAt H (J x) x) ∧ Continuous J ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      Integrable D ∧ Integrable H ∧ Integrable J ∧
      (∀ N : ℕ, 10 ≤ N → Integrable (F₃ N) ∧ Integrable (F₅ N) ∧ Integrable (F₇ N)) ∧
      Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^3*F₃ N x-(-a^2/3)*D (x/c)|) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^5*F₅ N x-(4*a^3/15)*H (x/c)|) atTop (𝓝 0) ∧
      Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^7*F₇ N x-(-8*a^4/175)*J (x/c)|) atTop (𝓝 0) := by
  intro c a F F₃ F₅ F₇
  obtain ⟨L,hL,g,D,H,J,hD,hH,hJ,hJC,hTail,hI,hN⟩ := exists_integrable_bridgeEnergy_profile_approximations
  let P : Fin 3 → ℝ → ℝ := ![D,H,J]
  let s (N : ℕ) := Real.sqrt (poissonSwitchBridgeEnergyOmittedVariance N)
  let B := L*(2*bridgeEnergyRemainderFifthBound)
  have hc : 0 < c := by unfold c; positivity
  have hS (p : ℕ) (hp : p ≤ 7) :
      Tendsto (fun N : ℕ ↦ (N:ℝ)^p*(s N)^5) atTop (𝓝 0) := by
    rcases lt_or_eq_of_le hp with hl | rfl
    · exact tendsto_lower_power_mul_of_scaled_tendsto hl
        (f:=fun N ↦ (s N)^5) tendsto_seventh_power_mul_sqrt_omittedVariance_pow_five
    · exact tendsto_seventh_power_mul_sqrt_omittedVariance_pow_five
  have hScale (p : ℕ) (hp : p ≤ 7) (R : ℕ → ProbabilityMeasure ℝ) (V C W : ℕ → ℝ)
      (b : Fin 3 → ℝ)
      (hMom : ∀ N, BridgeEnergyReferenceMomentBounds N (R N) (V N) (C N) (W N))
      (hCoeff : ∀ i, Tendsto (fun N : ℕ ↦ (N:ℝ)^p*
        bridgeEnergyTailCorrectionCoefficients N (V N) (C N) (W N) i) atTop (𝓝 (b i))) :
      let Q (N : ℕ) := poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N (R N)
      (∀ N, 10 ≤ N → Integrable (F Q N)) ∧
      Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^p*F Q N x-∑ i, b i*P i (x/c)|) atTop (𝓝 0) := by
    intro Q
    let A (N : ℕ) := bridgeEnergyTailCorrectionCoefficients N (V N) (C N) (W N)
    let ε (N : ℕ) := 2*L*poissonSwitchBridgeEnergyOmittedMean N
    let U (N : ℕ) (u : ℝ) := F Q N (c*u)
    let R' (N : ℕ) := B*(s N)^5
    have hε : Tendsto ε atTop (𝓝 0) := by
      simpa only [ε,mul_zero] using tendsto_poissonSwitchBridgeEnergyOmittedMean.const_mul (2*L)
    have hR' : Tendsto (fun N : ℕ ↦ (N:ℝ)^p*R' N) atTop (𝓝 0) := by
      have h := (hS p hp).const_mul B
      rw [mul_zero] at h
      convert h using 1
      funext N
      unfold R'
      ring
    have hApprox (N : ℕ) (hn : 10 ≤ N) :
        ∃ PN : Fin 3 → ℝ → ℝ,
          (∀ i, Integrable (PN i) ∧ (∫ u, |PN i u-P i u|) ≤ ε N) ∧
          Integrable (fun u ↦ U N u-∑ i, A N i*PN i u) ∧
          (∫ u, |U N u-∑ i, A N i*PN i u|) ≤ R' N := by
      obtain ⟨PN,hPN,hRem⟩ := hN N hn
      obtain ⟨h₄,h₅,hMean,hV,hC,hW,hB⟩ := hMom N
      obtain ⟨hInt,hBound⟩ := hRem (R N) (V N) (C N) (W N) h₄ h₅ hMean hV hC hW
      refine ⟨PN,hPN,hInt,hBound.trans ?_⟩
      have hTrue := (integrable_and_abs_fifth_poissonSwitchBridgeEnergy_remainders_le N).2.1
      change _ ≤ (240*Real.exp 1)*(4*s N)^5 at hTrue
      rw [mul_pow,← mul_assoc] at hTrue
      have hK : (240*Real.exp 1)*4^5 ≤ bridgeEnergyRemainderFifthBound :=
        le_add_of_nonneg_right standardGaussianAbsoluteFifthMoment_nonneg
      have hTrue' := hTrue.trans (mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ (s N)^5))
      have hSum := mul_le_mul_of_nonneg_left (add_le_add hTrue' hB) hL
      exact hSum.trans_eq (by unfold R' B; ring)
    refine ⟨fun N hn ↦ ?_,?_⟩
    · obtain ⟨PN,hPN,hRem,_⟩ := hApprox N hn
      have hP := integrable_finsetSum Finset.univ (fun i _ ↦ ((hPN i).1.const_mul (A N i)))
      have hU : Integrable (U N) := (hRem.add hP).congr
        (ae_of_all _ fun u ↦ sub_add_cancel (U N u) _)
      exact (integrable_comp_mul_left_iff (F Q N) hc.ne').mp hU
    · have hRaw := tendsto_integral_abs_scaled_of_integrable_correction p (D:=P) hI hCoeff hε hR'
        ((eventually_ge_atTop 10).mono fun N hn ↦ hApprox N hn)
      have h := hRaw.const_mul c
      rw [mul_zero] at h
      refine h.congr (fun N ↦ ?_)
      let E (u : ℝ) := |(N:ℝ)^p*U N u-∑ i, b i*P i u|
      have he (x : ℝ) : E (x/c) = |(N:ℝ)^p*F Q N x-∑ i, b i*P i (x/c)| := by
        unfold E U
        rw [← mul_div_assoc,mul_div_cancel_left₀ x hc.ne']
      simp_rw [← he]
      rw [Measure.integral_comp_div E c,abs_of_pos hc,smul_eq_mul]
  have h₃ := hScale 3 (by decide) poissonSwitchBridgeEnergyDiracRemainderLaw
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) ![-a^2/3,0,0]
    bridgeEnergyReferenceMomentBounds_dirac tendsto_scaled_bridgeEnergyTailCorrectionCoefficients_dirac
  have h₅ := hScale 5 (by decide) poissonSwitchBridgeEnergyGaussianRemainderLaw
    poissonSwitchBridgeEnergyOmittedVariance (fun _ ↦ 0)
    (fun N ↦ 3*(poissonSwitchBridgeEnergyOmittedVariance N)^2) ![0,4*a^3/15,0]
    bridgeEnergyReferenceMomentBounds_gaussian tendsto_scaled_bridgeEnergyTailCorrectionCoefficients_gaussian
  have h₇ := hScale 7 (by decide) poissonSwitchBridgeEnergyShiftedGammaRemainderLaw
    poissonSwitchBridgeEnergyOmittedVariance (fun N ↦ 8*poissonSwitchBridgeSineVariancePowerTail 3 N)
    (fun N ↦ 3*(poissonSwitchBridgeEnergyOmittedVariance N)^2+48*poissonSwitchBridgeSineVariancePowerTail 4 N-
      poissonSwitchBridgeEnergyRemainderFourthDifference N) ![0,0,-8*a^4/175]
    bridgeEnergyReferenceMomentBounds_shiftedGamma tendsto_scaled_bridgeEnergyTailCorrectionCoefficients_shiftedGamma
  have hQ₃ : (fun N ↦ poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N
      (poissonSwitchBridgeEnergyDiracRemainderLaw N)) =
      poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw :=
    funext fun N ↦ (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw_eq_diracRemainder N).symm
  have hQ₅ : (fun N ↦ poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N
      (poissonSwitchBridgeEnergyGaussianRemainderLaw N)) =
      poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw := rfl
  have hQ₇ : (fun N ↦ poissonCountNormalizedSwitchBridgeEnergyWithRemainderLaw N
      (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N)) =
      poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw := rfl
  dsimp only at h₃ h₅ h₇
  rw [hQ₃] at h₃
  rw [hQ₅] at h₅
  rw [hQ₇] at h₇
  refine ⟨g,D,H,J,hD,hH,hJ,hJC,hTail,hI 0,hI 1,hI 2,
    fun N hn ↦ ⟨h₃.1 N hn,h₅.1 N hn,h₇.1 N hn⟩,?_,?_,?_⟩
  · simpa only [Fin.sum_univ_succ,Fin.sum_univ_zero,P,Matrix.cons_val_zero,Matrix.cons_val_succ,zero_mul,add_zero] using h₃.2
  · simpa only [Fin.sum_univ_succ,
      Fin.sum_univ_zero,P,Matrix.cons_val_zero,Matrix.cons_val_succ,zero_mul,add_zero,zero_add] using h₅.2
  · simpa only [Fin.sum_univ_succ,
      Fin.sum_univ_zero,P,Matrix.cons_val_zero,Matrix.cons_val_succ,zero_mul,add_zero,zero_add] using h₇.2

end NHBandPoisson.PlanarPoissonSample
