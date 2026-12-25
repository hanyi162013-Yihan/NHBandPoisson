module

public import NHBandPoisson.PoissonConditionedEnergyIntegratedTail
public import NHBandPoisson.CompensatedBridgeEnergyWassersteinLimits
public import NHBandPoisson.ScaledUniformErrorDiagonal

/-! The finite Poisson energy converges in Wasserstein-1 under count
conditioning. A common slow mode count transfers the three approximation
constants without clipping either law. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NHBandPoisson

theorem abs_toReal_realWassersteinOne_sub_le_integral_abs_tail_sub
    (P P' Q : ProbabilityMeasure ℝ)
    (hA : Integrable (fun t ↦ (P : Measure ℝ).real (Ioi t)-(P' : Measure ℝ).real (Ioi t)))
    (hB : Integrable (fun t ↦ (P' : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t))) :
    realWassersteinOne P Q ≠ ∞ ∧
    |(realWassersteinOne P Q).toReal-(realWassersteinOne P' Q).toReal| ≤
      ∫ t, |(P : Measure ℝ).real (Ioi t)-(P' : Measure ℝ).real (Ioi t)| := by
  let F (U : ProbabilityMeasure ℝ) (t : ℝ) := (U : Measure ℝ).real (Ioi t)-(Q : Measure ℝ).real (Ioi t)
  let G (t : ℝ) := (P : Measure ℝ).real (Ioi t)-(P' : Measure ℝ).real (Ioi t)
  have hSum (t : ℝ) : G t+F P' t = F P t := by unfold F G; ring
  have hI : Integrable (F P) := (hA.add hB).congr (ae_of_all _ hSum)
  refine ⟨?_,?_⟩
  · rw [realWassersteinOne_eq_ofReal_integral_abs_tail_sub P Q hI]
    exact ENNReal.ofReal_ne_top
  · rw [toReal_realWassersteinOne_eq_integral_abs_tail_sub P Q hI,
      toReal_realWassersteinOne_eq_integral_abs_tail_sub P' Q hB]
    have hB' : Integrable (F P') := hB
    have h := abs_integral_abs_sub_le_integral_abs_sub hI hB'
    have he (t : ℝ) : F P t-F P' t = G t := by unfold F G; ring
    simpa only [he,F,G] using h

namespace PlanarPoissonSample

theorem eventually_uniform_poissonSwitchEnergyGivenEndpoint_wassersteinOne
    (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ≤ B,
      let w := realWassersteinOne (poissonSwitchEnergyGivenEndpointLaw n a)
        poissonCountNormalizedSwitchBridgeEnergyLimitLaw
      w ≠ ∞ ∧ w.toReal < ε := by
  filter_upwards [eventually_uniform_poissonSwitchEnergyGivenEndpoint_integrated_tail B ε hε] with n hn a ha
  obtain ⟨hI,hB⟩ := hn a ha
  let P := poissonSwitchEnergyGivenEndpointLaw n a
  let Q := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  refine ⟨?_,?_⟩
  · rw [realWassersteinOne_eq_ofReal_integral_abs_tail_sub P Q hI]
    exact ENNReal.ofReal_ne_top
  · rw [toReal_realWassersteinOne_eq_integral_abs_tail_sub P Q hI]
    exact hB

def PoissonSwitchEnergyGivenEndpointWassersteinLimit
    (N : ℕ → ℕ) (q : ℕ) (Q : ℕ → ProbabilityMeasure ℝ) (K : ℝ) : Prop :=
  ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ a ≤ B,
    let w := realWassersteinOne (poissonSwitchEnergyGivenEndpointLaw n a) (Q (N n))
    w ≠ ∞ ∧ |(N n:ℝ)^q*w.toReal-K| < ε

set_option maxHeartbeats 3500000 in
theorem exists_poissonSwitchEnergyGivenEndpoint_all_wassersteinOne_limits_on_diagonal :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ (q : ℕ), ∀ (Q : ℕ → ProbabilityMeasure ℝ) (K : ℝ),
        (∀ᶠ R in atTop, Integrable (fun t ↦
          (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi t)-
            (Q R : Measure ℝ).real (Ioi t))) →
        Tendsto (fun R : ℕ ↦ (R:ℝ)^q*(realWassersteinOne
          poissonCountNormalizedSwitchBridgeEnergyLimitLaw (Q R)).toReal) atTop (𝓝 K) →
        PoissonSwitchEnergyGivenEndpointWassersteinLimit N q Q K := by
  let P := poissonSwitchEnergyGivenEndpointLaw
  let P' := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let S (k : ℕ) := Iic (k:ℝ)
  let U (n : ℕ) (a : ℝ) (_ : Unit) :=
    ∫ t, |(P n a : Measure ℝ).real (Ioi t)-(P' : Measure ℝ).real (Ioi t)|
  have hS : Monotone S := fun _ _ h ↦ Iic_subset_Iic.mpr (by exact_mod_cast h)
  have hU (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ a ∈ S k, ∀ u : Unit, |U n a u-0| < ε := by
    filter_upwards [eventually_uniform_poissonSwitchEnergyGivenEndpoint_integrated_tail (k:ℝ) ε hε]
      with n hn a ha u
    rw [sub_zero,abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact (hn a ha).2
  obtain ⟨N,hMono,hN,hE⟩ := exists_monotone_atTop_diagonal_all_scaled_uniform_errors hS hU
  refine ⟨N,hMono,hN,?_⟩
  intro q Q K hIQ h B ε hε
  obtain ⟨k,hk⟩ := exists_nat_ge B
  obtain ⟨n₀,hn₀⟩ := Metric.tendsto_atTop.mp (h.comp hN) (ε/2) (half_pos hε)
  filter_upwards [hE q k (ε/2) (half_pos hε),eventually_ge_atTop n₀,
    hN.eventually hIQ,
    eventually_uniform_poissonSwitchEnergyGivenEndpoint_integrated_tail B 1 zero_lt_one]
    with n hSmall h₀ h₁ hA a ha
  let W := (realWassersteinOne (P n a) (Q (N n))).toReal
  let W' := (realWassersteinOne P' (Q (N n))).toReal
  obtain ⟨hFin,hCmp⟩ := abs_toReal_realWassersteinOne_sub_le_integral_abs_tail_sub
    (P n a) P' (Q (N n)) (hA a ha).1 h₁
  refine ⟨hFin,?_⟩
  have he₁ : |(N n:ℝ)^q*(W-W')| < ε/2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N n:ℝ)^q)]
    apply (mul_le_mul_of_nonneg_left hCmp (by positivity)).trans_lt
    have hsmall := hSmall a (ha.trans hk) ()
    rw [sub_zero,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (N n:ℝ)^q),
      abs_of_nonneg (show 0 ≤ U n a () from integral_nonneg fun _ ↦ abs_nonneg _)] at hsmall
    exact hsmall
  have he₂ : |(N n:ℝ)^q*W'-K| < ε/2 := by
    simpa only [Real.dist_eq,W',Function.comp_apply] using hn₀ n h₀
  change |(N n:ℝ)^q*W-K| < ε
  have he : (N n:ℝ)^q*W-K = (N n:ℝ)^q*(W-W')+((N n:ℝ)^q*W'-K) := by ring
  rw [he]
  exact (abs_add_le _ _).trans_lt ((add_lt_add he₁ he₂).trans_eq (by ring))

theorem exists_poissonSwitchEnergyGivenEndpoint_wassersteinOne_limits_on_diagonal (p : ℕ) :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∀ (q : ℕ), q ≤ p → ∀ (Q : ℕ → ProbabilityMeasure ℝ) (K : ℝ),
        (∀ᶠ R in atTop, Integrable (fun t ↦
          (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi t)-
            (Q R : Measure ℝ).real (Ioi t))) →
        Tendsto (fun R : ℕ ↦ (R:ℝ)^q*(realWassersteinOne
          poissonCountNormalizedSwitchBridgeEnergyLimitLaw (Q R)).toReal) atTop (𝓝 K) →
        PoissonSwitchEnergyGivenEndpointWassersteinLimit N q Q K := by
  obtain ⟨N,hMono,hN,h⟩ := exists_poissonSwitchEnergyGivenEndpoint_all_wassersteinOne_limits_on_diagonal
  exact ⟨N,hMono,hN,fun q _ ↦ h q⟩

set_option maxHeartbeats 3500000 in
theorem exists_poissonSwitchEnergyGivenEndpoint_compensatedWassersteinOne_limits :
    ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
      ∃ g D H J : ℝ → ℝ,
        (∀ x, HasDerivAt g (D x) x) ∧ (∀ x, HasDerivAt D (H x) x) ∧
        (∀ x, HasDerivAt H (J x) x) ∧
        (∀ s t : ℝ, ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
          unitIntervalPathEnergy).real (Ioi s) -
          ((poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ)).map
            unitIntervalPathEnergy).real (Ioi t) = ∫ u in s..t, g u) ∧
        let c := (4/Real.pi)⁻¹
        let a := poissonSwitchVarianceRate/Real.pi^2
        let K₃ := c*(a^2/3)*(∫ u, |D u|)
        let K₅ := c*(4*a^3/15)*(∫ u, |H u|)
        let K₇ := c*(8*a^4/175)*(∫ u, |J u|)
        0 < K₃ ∧ 0 < K₅ ∧ 0 < K₇ ∧
        PoissonSwitchEnergyGivenEndpointWassersteinLimit N 3
          poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw K₃ ∧
        PoissonSwitchEnergyGivenEndpointWassersteinLimit N 5
          poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw K₅ ∧
        PoissonSwitchEnergyGivenEndpointWassersteinLimit N 7
          poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw K₇ := by
  obtain ⟨N,hMono,hN,hRate⟩ := exists_poissonSwitchEnergyGivenEndpoint_wassersteinOne_limits_on_diagonal 7
  obtain ⟨g,D,H,J,hD,hH,hJ,hTail,_,hPos₃,hPos₅,hPos₇,h₃,h₅,h₇⟩ :=
    exists_compensated_energy_wassersteinOne_limits
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,hI,_,_,_⟩ := exists_tendsto_integral_abs_compensated_energy_tail_profiles
  exact ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hTail,hPos₃,hPos₅,hPos₇,
    hRate 3 (by decide) _ _ ((eventually_ge_atTop 10).mono fun N hn ↦ (hI N hn).1) h₃,
    hRate 5 (by decide) _ _ ((eventually_ge_atTop 10).mono fun N hn ↦ (hI N hn).2.1) h₅,
    hRate 7 (by decide) _ _ ((eventually_ge_atTop 10).mono fun N hn ↦ (hI N hn).2.2) h₇⟩

end PlanarPoissonSample

end NHBandPoisson
