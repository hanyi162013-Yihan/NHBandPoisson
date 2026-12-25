module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyGammaQuadratureSharp
public import NHBandPoisson.SwitchEnergyMatrixTailProfileTransfer
public import NHBandPoisson.SwitchEnergyCompensatedMatrixTailCrossings

/-! A single growing mode count transfers the signed error profiles,
opposite signs and clipped transport limits for every fixed gamma order. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

def BandSwitchEnergyGivenEndpointGammaQuadratureApproximation
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  let c := (4/Real.pi)⁻¹
  ∃ N : ℕ → ℕ, Monotone N ∧ Tendsto N atTop atTop ∧
    ∀ (d : ℕ) (hd : 0 < d),
      ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) (2*d+1),
        let b := poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
          poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d
        let Q (j : ℕ) := poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw j hd
        let J := D.value (2*d+1)
        let G (x : ℝ) := (-b)*J (x/c)
        let K := c*b*(∫ x, |J x|)
        0 < K ∧ BandSwitchEnergyGivenEndpointSignedTailProfile W L r s z N (4*d+3) Q G ∧
          BandSwitchEnergyGivenEndpointClippedWassersteinLimit W L r s z N (4*d+3) Q K ∧
          BandSwitchEnergyGivenEndpointTailErrorBothSigns W L r s z N
            (fun j x ↦ (Q j : Measure ℝ).real (Ioi x))

set_option maxHeartbeats 3900000 in
theorem exists_bandSwitchEnergyGivenEndpoint_gammaQuadratureApproximation
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointSwitchEndpointEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchEndpointEnergyLimitLaw)) :
    BandSwitchEnergyGivenEndpointGammaQuadratureApproximation W L r s z := by
  let c := (4/Real.pi)⁻¹
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨N,hMono,hN,hTransfer⟩ :=
    exists_bandSwitchEnergyGivenEndpoint_signedTailProfile_and_clippedWasserstein_on_diagonal W L r s z hLaw
  refine ⟨N,hMono,hN,?_⟩
  intro d hd
  let b := poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
    poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d
  let Q (j : ℕ) := poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw j hd
  let F (j : ℕ) (x : ℝ) := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x)-
    (Q j : Measure ℝ).real (Ioi x)
  obtain ⟨D,hF,hU,hI⟩ := exists_scaled_gammaQuadrature_tail_profiles hd
  let J := D.value (2*d+1)
  let G (x : ℝ) := (-b)*J (x/c)
  let K := c*b*(∫ x, |J x|)
  have hJ := D.bounds (2*d+1) le_rfl
  have hb : 0 < b := mul_pos (poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient_pos d)
    (tendsto_scaled_poissonSwitchBridgeEnergyGammaQuadratureDefect hd).1
  have hG : Integrable G := by
    simpa only [G,div_eq_inv_mul] using (hJ.translation.integrable.comp_mul_left' (inv_ne_zero hc.ne')).const_mul (-b)
  obtain ⟨hPos,hNeg⟩ := D.exists_pos_value_both_signs ae_poissonSwitchBridgeEnergyRawLaw_nonneg
    (j:=2*d) (Nat.lt_succ_self _)
  have ⟨x,_,hx⟩ := hPos
  have hK : 0 < K := mul_pos (mul_pos hc hb) (integral_pos_of_integrable_nonneg_nonzero hJ.continuous.abs
    hJ.translation.integrable.abs (fun _ ↦ abs_nonneg _) (abs_ne_zero.mpr hx.ne'))
  have hNorm : Tendsto (fun j : ℕ ↦ (j:ℝ)^(4*d+3)*(∫ x, |F j x|)) atTop (𝓝 K) := by
    have h := tendsto_scaled_integral_abs_of_integrated_profile (4*d+3)
      (F:=F) (P:=J) (b:= -b) (c:=c) (Eventually.of_forall hF) hJ.translation.integrable hc hI
    simpa only [abs_neg,abs_of_pos hb,K] using h
  obtain ⟨hProfile,hTransport⟩ := hTransfer (4*d+3) Q G K hF hG hU hI hNorm
  refine ⟨D,hK,hProfile,hTransport,?_⟩
  refine bandSwitchEnergyGivenEndpointTailErrorBothSigns_of_profile W L r s z N
    (fun j t ↦ (Q j : Measure ℝ).real (Ioi t)) (4*d+3) (neg_ne_zero.mpr hb.ne') hc hPos hNeg ?_
  intro B ε hε
  filter_upwards [hProfile B ε hε] with n hn v w a ha t
  exact hn v w a ha t

end NHBandPoisson
