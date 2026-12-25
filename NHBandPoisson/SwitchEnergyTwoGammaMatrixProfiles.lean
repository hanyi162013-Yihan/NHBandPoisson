module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaSharp
public import NHBandPoisson.SwitchEnergyMatrixTailProfileTransfer

/-! One slowly growing mode count transfers the signed eleventh-power
profile and the clipped Wasserstein constant to the conditional matrix laws. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def BandSwitchEnergyGivenEndpointTwoGammaProfile
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) (N : ℕ → ℕ) (J : ℝ → ℝ) : Prop :=
  let b := 1024*(poissonSwitchVarianceRate/Real.pi^2)^6/130977
  ∀ B : ℝ, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ (v w : Bool) (a : ℝ), a ≤ B → ∀ x : ℝ,
    let P := bandSwitchEnergyGivenEndpointLaw (W:=W n) (L:=L n) (s n) (z n) (r n) v w a
    let Q := poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw (N n)
    |(N n:ℝ)^11*((P : Measure ℝ).real (Ioi x)-(Q : Measure ℝ).real (Ioi x))+
      b*J (x/(4/Real.pi)⁻¹)| < ε

def BandSwitchEnergyGivenEndpointTwoGammaApproximation
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  let c := (4/Real.pi)⁻¹
  let b := 1024*(poissonSwitchVarianceRate/Real.pi^2)^6/130977
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 5,
      let K := c*b*(∫ x, |D.value 5 x|)
      0 < K ∧ BandSwitchEnergyGivenEndpointTwoGammaProfile W L r s z N (D.value 5) ∧
        BandSwitchEnergyGivenEndpointClippedWassersteinLimit W L r s z N 11
          poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw K

set_option maxHeartbeats 4500000 in
theorem exists_bandSwitchEnergyGivenEndpoint_twoGammaApproximation
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointTwoGammaApproximation W L r s z := by
  let P' := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
  let Q := poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw
  let F (N : ℕ) (x : ℝ) := (P' : Measure ℝ).real (Ioi x)-(Q N : Measure ℝ).real (Ioi x)
  let c := (4/Real.pi)⁻¹
  let b := 1024*(poissonSwitchVarianceRate/Real.pi^2)^6/130977
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := by unfold b; positivity [poissonSwitchVarianceRate_pos]
  obtain ⟨N,hMono,hN,hTransfer⟩ :=
    exists_bandSwitchEnergyGivenEndpoint_signedTailProfile_and_clippedWasserstein_on_diagonal W L r s z hLaw
  obtain ⟨D,hF,hU,hI⟩ := exists_eleventh_power_twoGamma_tail_profiles
  let J := D.value 5
  let K := c*b*(∫ x, |J x|)
  let G (x : ℝ) := (-b)*J (x/c)
  have hJ := D.bounds 5 (Nat.le_refl 5)
  have hG : Integrable G := by
    simpa only [G,div_eq_inv_mul] using (hJ.translation.integrable.comp_mul_left' (inv_ne_zero hc.ne')).const_mul (-b)
  have hK : 0 < K := by
    obtain ⟨x,_,hx⟩ := D.exists_pos_value_ne_zero ae_poissonSwitchBridgeEnergyRawLaw_nonneg (Nat.le_refl 5)
    exact mul_pos (mul_pos hc hb) (integral_pos_of_integrable_nonneg_nonzero hJ.continuous.abs
      hJ.translation.integrable.abs (fun _ ↦ abs_nonneg _) (abs_ne_zero.mpr hx))
  have hNorm : Tendsto (fun N : ℕ ↦ (N:ℝ)^11*(∫ x, |F N x|)) atTop (𝓝 K) := by
    have h := tendsto_scaled_integral_abs_of_integrated_profile 11
      (F:=F) (P:=J) (b:= -b) (c:=c) (Eventually.of_forall hF) hJ.translation.integrable hc hI
    simpa only [abs_neg,abs_of_pos hb,K] using h
  obtain ⟨hProfile,hTransport⟩ := hTransfer 11 Q G K hF hG hU hI hNorm
  refine ⟨N,hMono,hN,D,hK,?_,hTransport⟩
  intro B ε hε
  filter_upwards [hProfile B ε hε] with n hn v w a ha x
  simpa only [G,neg_mul,sub_neg_eq_add] using hn v w a ha x

end NHBandPoisson
