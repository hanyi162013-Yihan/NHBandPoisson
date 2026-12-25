module

public import NHBandPoisson.ClippedTailCostComparison

/-! Clipping the reference laws and the bridge at the growing
retained-mode count preserves the three leading transport constants. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem tendsto_scaled_clipped_realWassersteinOne_of_integrated_tail_profile
    (p : ℕ) (P : ProbabilityMeasure ℝ) (Q : ℕ → ProbabilityMeasure ℝ) {G : ℝ → ℝ} {K : ℝ} :
    let T (N : ℕ) (t : ℝ) := (P : Measure ℝ).real (Ioi t)-(Q N : Measure ℝ).real (Ioi t)
    (∀ᶠ N in atTop, Integrable (T N)) → Integrable G →
    Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^p*T N x-G x|) atTop (𝓝 0) →
    Tendsto (fun N : ℕ ↦ (N:ℝ)^p*(∫ x, |T N x|)) atTop (𝓝 K) →
    Tendsto (fun N : ℕ ↦ (N:ℝ)^p*(realWassersteinOne (clippedRealProbabilityLaw N P)
      (clippedRealProbabilityLaw N (Q N))).toReal) atTop (𝓝 K) := by
  intro T hT hG h hK
  refine (tendsto_scaled_setIntegral_abs_of_integrated_profile p hT hG h hK).congr fun N ↦ ?_
  rw [toReal_realWassersteinOne_clipped_eq_integral_abs_tail_sub _ _ (Nat.cast_nonneg _)]

namespace PlanarPoissonSample

set_option maxHeartbeats 3000000 in
theorem exists_clipped_compensated_energy_wassersteinOne_limits :
    let c := (4/Real.pi)⁻¹
    let a := poissonSwitchVarianceRate/Real.pi^2
    let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    let W (Q : ℕ → ProbabilityMeasure ℝ) (N : ℕ) :=
      (realWassersteinOne (clippedRealProbabilityLaw N P)
        (clippedRealProbabilityLaw N (Q N))).toReal
    ∃ g D H J : ℝ → ℝ,
      (∀ x, HasDerivAt g (D x) x) ∧ (∀ x, HasDerivAt D (H x) x) ∧
      (∀ x, HasDerivAt H (J x) x) ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      let K₃ := c*(a^2/3)*(∫ u, |D u|)
      let K₅ := c*(4*a^3/15)*(∫ u, |H u|)
      let K₇ := c*(8*a^4/175)*(∫ u, |J u|)
      0 < K₃ ∧ 0 < K₅ ∧ 0 < K₇ ∧
      Tendsto (fun N : ℕ ↦ (N:ℝ)^3*W poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N)
        atTop (𝓝 K₃) ∧
      Tendsto (fun N : ℕ ↦ (N:ℝ)^5*W poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N)
        atTop (𝓝 K₅) ∧
      Tendsto (fun N : ℕ ↦ (N:ℝ)^7*W poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N)
        atTop (𝓝 K₇) := by
  intro c a P W
  obtain ⟨g,D,H,J,hD,hH,hJ,_,hTail,hPos₃,hPos₅,hPos₇,hK₃,hK₅,hK₇⟩ :=
    exists_compensated_energy_integrated_tail_distance_limits
  obtain ⟨_,D',H',J',_,_,_,_,_,hDI,hHI,hJI,hI,h₃,h₅,h₇⟩ :=
    exists_tendsto_integral_abs_compensated_energy_tail_profiles
  have hc : 0 < c := by unfold c; positivity
  have hG {f : ℝ → ℝ} (hF : Integrable f) (b : ℝ) :
      Integrable (fun x ↦ b*f (x/c)) := by
    simpa only [div_eq_inv_mul] using (hF.comp_mul_left' (inv_ne_zero hc.ne')).const_mul b
  refine ⟨g,D,H,J,hD,hH,hJ,hTail,hPos₃,hPos₅,hPos₇,?_,?_,?_⟩
  · exact tendsto_scaled_clipped_realWassersteinOne_of_integrated_tail_profile 3 P _
      ((eventually_ge_atTop 10).mono fun N hn ↦ (hI N hn).1) (hG hDI (-a^2/3)) h₃ hK₃
  · exact tendsto_scaled_clipped_realWassersteinOne_of_integrated_tail_profile 5 P _
      ((eventually_ge_atTop 10).mono fun N hn ↦ (hI N hn).2.1) (hG hHI (4*a^3/15)) h₅ hK₅
  · exact tendsto_scaled_clipped_realWassersteinOne_of_integrated_tail_profile 7 P _
      ((eventually_ge_atTop 10).mono fun N hn ↦ (hI N hn).2.2) (hG hJI (-8*a^4/175)) h₇ hK₇

end PlanarPoissonSample

end NHBandPoisson
