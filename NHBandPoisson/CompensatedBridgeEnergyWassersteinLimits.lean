module

public import NHBandPoisson.IntegratedCompensatedBridgeEnergyDistances
public import NHBandPoisson.RealWassersteinOne

/-! The integrated error limits give exact asymptotics for the
minimum expected energy displacement over all couplings. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 3000000 in
theorem exists_compensated_energy_wassersteinOne_limits :
    let c := (4/Real.pi)⁻¹
    let a := poissonSwitchVarianceRate/Real.pi^2
    let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    let W₃ (N : ℕ) := realWassersteinOne P (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N)
    let W₅ (N : ℕ) := realWassersteinOne P (poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N)
    let W₇ (N : ℕ) := realWassersteinOne P (poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N)
    ∃ g D H J : ℝ → ℝ,
      (∀ x, HasDerivAt g (D x) x) ∧ (∀ x, HasDerivAt D (H x) x) ∧
      (∀ x, HasDerivAt H (J x) x) ∧
      (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
        unitIntervalPathEnergy).real (Ioi s) -
        ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
      (∀ N : ℕ, 10 ≤ N → W₃ N ≠ ∞ ∧ W₅ N ≠ ∞ ∧ W₇ N ≠ ∞) ∧
      let K₃ := c*(a^2/3)*(∫ u, |D u|)
      let K₅ := c*(4*a^3/15)*(∫ u, |H u|)
      let K₇ := c*(8*a^4/175)*(∫ u, |J u|)
      0 < K₃ ∧ 0 < K₅ ∧ 0 < K₇ ∧
      Tendsto (fun N : ℕ ↦ (N:ℝ)^3*(W₃ N).toReal) atTop (𝓝 K₃) ∧
      Tendsto (fun N : ℕ ↦ (N:ℝ)^5*(W₅ N).toReal) atTop (𝓝 K₅) ∧
      Tendsto (fun N : ℕ ↦ (N:ℝ)^7*(W₇ N).toReal) atTop (𝓝 K₇) := by
  intro c a P W₃ W₅ W₇
  obtain ⟨g,D,H,J,hD,hH,hJ,_,hTail,hP₃,hP₅,hP₇,h₃,h₅,h₇⟩ :=
    exists_compensated_energy_integrated_tail_distance_limits
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hI,_,_,_⟩ :=
    exists_tendsto_integral_abs_compensated_energy_tail_profiles
  have hApply (p : ℕ) (Q : ℕ → ProbabilityMeasure ℝ) {K : ℝ}
      (hIQ : ∀ N, 10 ≤ N → Integrable (fun t ↦ (P : Measure ℝ).real (Ioi t)-(Q N : Measure ℝ).real (Ioi t)))
      (h : Tendsto (fun N : ℕ ↦ (N:ℝ)^p*
        (∫ t, |(P : Measure ℝ).real (Ioi t)-(Q N : Measure ℝ).real (Ioi t)|)) atTop (𝓝 K)) :
      (∀ N, 10 ≤ N → realWassersteinOne P (Q N) ≠ ∞) ∧
        Tendsto (fun N : ℕ ↦ (N:ℝ)^p*(realWassersteinOne P (Q N)).toReal) atTop (𝓝 K) := by
    refine ⟨fun N hn ↦ ?_,h.congr' ?_⟩
    · rw [realWassersteinOne_eq_ofReal_integral_abs_tail_sub P (Q N) (hIQ N hn)]
      exact ENNReal.ofReal_ne_top
    · filter_upwards [eventually_ge_atTop 10] with N hn
      rw [toReal_realWassersteinOne_eq_integral_abs_tail_sub P (Q N) (hIQ N hn)]
  obtain ⟨hF₃,hT₃⟩ := hApply 3 _ (fun N hn ↦ (hI N hn).1) h₃
  obtain ⟨hF₅,hT₅⟩ := hApply 5 _ (fun N hn ↦ (hI N hn).2.1) h₅
  obtain ⟨hF₇,hT₇⟩ := hApply 7 _ (fun N hn ↦ (hI N hn).2.2) h₇
  exact ⟨g,D,H,J,hD,hH,hJ,hTail,fun N hn ↦ ⟨hF₃ N hn,hF₅ N hn,hF₇ N hn⟩,
    hP₃,hP₅,hP₇,hT₃,hT₅,hT₇⟩

end NHBandPoisson.PlanarPoissonSample
