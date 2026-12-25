module

public import NHBandPoisson.ClippedCompensatedBridgeEnergyLimits
public import NHBandPoisson.SwitchEnergyUniformConditioningLevel

/-! With both laws clipped at the growing mode count, the conditional
matrix transport errors have the three bridge-energy limits. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def BandSwitchEnergyGivenEndpointClippedWassersteinLimit
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (N : ℕ → ℕ) (q : ℕ)
    (Q : ℕ → ProbabilityMeasure ℝ) (K : ℝ) : Prop :=
  ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B →
    let U := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
    let R : ℝ := N n
    |(N n:ℝ)^q*(realWassersteinOne (clippedRealProbabilityLaw R U)
      (clippedRealProbabilityLaw R (Q (N n)))).toReal-K| < ε

def BandSwitchEnergyGivenEndpointCompensatedClippedTransport
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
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
      BandSwitchEnergyGivenEndpointClippedWassersteinLimit W L r s z N 3
        poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw K₃ ∧
      BandSwitchEnergyGivenEndpointClippedWassersteinLimit W L r s z N 5
        poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw K₅ ∧
      BandSwitchEnergyGivenEndpointClippedWassersteinLimit W L r s z N 7
        poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw K₇

set_option maxHeartbeats 2550000 in
theorem exists_bandSwitchEnergyGivenEndpoint_compensatedClippedTransport
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointCompensatedClippedTransport W L r s z := by
  let S (k : ℕ) : Set (ℝ × Bool × Bool) := {i | i.1 ≤ (k:ℝ)}
  let P (n : ℕ) (i : ℝ × Bool × Bool) :=
    bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) i.2.1 i.2.2 i.1
  let P' := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  have hS : Monotone S := by
    intro k l hkl i hi
    exact (show i.1 ≤ (k:ℝ) from hi).trans (by exact_mod_cast hkl)
  have hT (k : ℕ) (e : ℝ) (he : 0 < e) :
      ∀ᶠ n in atTop, ∀ i ∈ S k, ∀ t : ℝ,
        |(P n i : Measure ℝ).real (Ioi t)-(P' : Measure ℝ).real (Ioi t)| < e := by
    have h := Filter.eventually_all.mpr fun v : Bool ↦ Filter.eventually_all.mpr fun w : Bool ↦
      eventually_uniform_bandSwitchEnergyGivenEndpoint_gt_of_upper_level W L r s z hLaw v w (k:ℝ) he
    filter_upwards [h] with n hn i hi t
    exact hn i.2.1 i.2.2 i.1 hi t
  obtain ⟨N,hMono,hN,hTail⟩ := exists_diagonal_clipped_cost_comparison 7 hS P P' hT
  obtain ⟨g,D,H,J,hD,hH,hJ,hG,hP₃,hP₅,hP₇,h₃,h₅,h₇⟩ :=
    exists_clipped_compensated_energy_wassersteinOne_limits
  have hTransfer (q : ℕ) (hq : q ≤ 7) (Q : ℕ → ProbabilityMeasure ℝ) {K : ℝ}
      (h : Tendsto (fun R : ℕ ↦ (R:ℝ)^q*(realWassersteinOne (clippedRealProbabilityLaw R P')
        (clippedRealProbabilityLaw R (Q R))).toReal) atTop (𝓝 K)) :
      BandSwitchEnergyGivenEndpointClippedWassersteinLimit W L r s z N q Q K := by
    intro B e he
    obtain ⟨k,hk⟩ := exists_nat_ge B
    have hR := Metric.tendsto_atTop.mp (h.comp hN) (e/2) (half_pos he)
    obtain ⟨n₀,hn₀⟩ := hR
    filter_upwards [hTail q hq k (e/2) (half_pos he),eventually_ge_atTop n₀] with n hn hnn v w a ha
    let R : ℝ := N n
    let U (V : ProbabilityMeasure ℝ) := (realWassersteinOne (clippedRealProbabilityLaw R V)
      (clippedRealProbabilityLaw R (Q (N n)))).toReal
    have he₁ : |(N n:ℝ)^q*(U (P n (a,v,w))-U P')| < e/2 :=
      hn (a,v,w) (ha.trans hk) (Q (N n))
    have he₂ : |(N n:ℝ)^q*U P'-K| < e/2 := by
      simpa only [Real.dist_eq,U,R,Function.comp_apply] using hn₀ n hnn
    change |(N n:ℝ)^q*U (P n (a,v,w))-K| < e
    have heq : (N n:ℝ)^q*U (P n (a,v,w))-K =
        (N n:ℝ)^q*(U (P n (a,v,w))-U P')+((N n:ℝ)^q*U P'-K) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans_lt ((add_lt_add he₁ he₂).trans_eq (by ring))
  exact ⟨N,hMono,hN,g,D,H,J,hD,hH,hJ,hG,hP₃,hP₅,hP₇,
    hTransfer 3 (by decide) _ h₃,hTransfer 5 (by decide) _ h₅,hTransfer 7 (by decide) _ h₇⟩

end NHBandPoisson
