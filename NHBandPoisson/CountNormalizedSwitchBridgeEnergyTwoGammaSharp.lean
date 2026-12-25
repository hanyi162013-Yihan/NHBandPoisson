module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaProfiles
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaTailLower
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaWorstTail
public import NHBandPoisson.IntegratedCompensatedBridgeEnergyDistances
public import NHBandPoisson.RealDensityDerivativeSigns
public import NHBandPoisson.RealWassersteinOne

/-! The uniform and integrated tail limits give sharp positive
Kolmogorov and Wasserstein constants and eventual sign changes. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 3600000 in
theorem exists_twoGamma_energy_distance_limits :
    let c := (4/Real.pi)⁻¹
    let a := poissonSwitchVarianceRate/Real.pi^2
    let b := 1024*a^6/130977
    let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    let Q := poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw
    ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 5,
      let κ := b*(⨆ t, |D.value 5 t|)
      let w := c*b*(∫ t, |D.value 5 t|)
      0 < κ ∧ 0 < w ∧
        Tendsto (fun N : ℕ ↦ (N:ℝ)^11*kolmogorovDistance P (Q N)) atTop (𝓝 κ) ∧
        Tendsto (fun N : ℕ ↦ (N:ℝ)^11*(realWassersteinOne P (Q N)).toReal) atTop (𝓝 w) ∧
        EventuallyBothSignsTailError P Q := by
  intro c a b P Q
  obtain ⟨D,hF,hU,hI⟩ := exists_eleventh_power_twoGamma_tail_profiles
  let J := D.value 5
  let F (N : ℕ) (t : ℝ) := (P : Measure ℝ).real (Ioi t)-(Q N : Measure ℝ).real (Ioi t)
  have hDJ : DensityDerivativeBounds J (D.bound 5) := D.bounds 5 le_rfl
  have hc : 0 < c := by unfold c; positivity
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (by positivity)
  have hb : 0 < b := by unfold b; positivity
  have hProfile : TendstoUniformly (fun (N : ℕ) t ↦ (N:ℝ)^11*F N t)
      (fun t ↦ (-b)*J (t/c)) atTop := hU
  have hNorm : Tendsto (fun N : ℕ ↦ ∫ t, |(N:ℝ)^11*F N t-(-b)*J (t/c)|) atTop (𝓝 0) := hI
  obtain ⟨hκ,hK⟩ := positive_tendsto_scaled_kolmogorovDistance_of_uniform_tail_profile
    11 P Q hc hDJ.pointwise hProfile exists_pos_eventually_twoGamma_tail_error_ge_eleventh_power
  have hW := tendsto_scaled_integral_abs_of_integrated_profile 11
    (Eventually.of_forall hF : ∀ᶠ N in atTop, Integrable (F N)) hDJ.translation.integrable hc hNorm
  simp only [abs_neg,abs_of_pos hb] at hκ hK hW
  obtain ⟨hPos,hNeg⟩ := D.exists_pos_value_both_signs ae_poissonSwitchBridgeEnergyRawLaw_nonneg (j:=4) (by decide)
  have ⟨t,_,ht⟩ := hPos
  have hL : 0 < ∫ t, |J t| := integral_pos_of_integrable_nonneg_nonzero hDJ.continuous.abs
    hDJ.translation.integrable.abs (fun _ ↦ abs_nonneg _) (abs_ne_zero.mpr ht.ne')
  refine ⟨D,hκ,mul_pos (mul_pos hc hb) hL,hK,?_,?_⟩
  · refine hW.congr fun N ↦ ?_
    rw [toReal_realWassersteinOne_eq_integral_abs_tail_sub P (Q N) (hF N)]
  · exact eventuallyBothSignsTailError_of_profile 11 P Q (neg_ne_zero.mpr hb.ne') hc hPos hNeg hProfile

end NHBandPoisson.PlanarPoissonSample
