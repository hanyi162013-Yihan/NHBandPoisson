module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyGammaQuadratureProfiles
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaWorstTail
public import NHBandPoisson.IntegratedCompensatedBridgeEnergyDistances
public import NHBandPoisson.RealDensityDerivativeSigns
public import NHBandPoisson.RealWassersteinOne

/-! Every fixed gamma quadrature order has sharp positive Kolmogorov
and Wasserstein-1 constants and two thresholds with opposite errors. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient_pos (d : ℕ) :
    0 < poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d := by
  unfold poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient
  positivity

set_option maxHeartbeats 3600000 in
theorem exists_gammaQuadrature_energy_distance_limits {d : ℕ} (hd : 0 < d) :
    let c := (4/Real.pi)⁻¹
    let b := poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
      poissonSwitchBridgeEnergyGammaQuadratureDefectLimit d
    let P := poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    let Q (N : ℕ) := poissonCountNormalizedSwitchBridgeEnergyGammaQuadratureLaw N hd
    ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) (2*d+1),
      let κ := b*(⨆ t, |D.value (2*d+1) t|)
      let w := c*b*(∫ t, |D.value (2*d+1) t|)
      0 < κ ∧ 0 < w ∧
        Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*kolmogorovDistance P (Q N)) atTop (𝓝 κ) ∧
        Tendsto (fun N : ℕ ↦ (N:ℝ)^(4*d+3)*(realWassersteinOne P (Q N)).toReal) atTop (𝓝 w) ∧
        EventuallyBothSignsTailError P Q := by
  intro c b P Q
  obtain ⟨D,hF,hU,hI⟩ := exists_scaled_gammaQuadrature_tail_profiles hd
  let J := D.value (2*d+1)
  let F (N : ℕ) (t : ℝ) := (P : Measure ℝ).real (Ioi t)-(Q N : Measure ℝ).real (Ioi t)
  have hDJ : DensityDerivativeBounds J (D.bound (2*d+1)) := D.bounds _ le_rfl
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := mul_pos (poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient_pos d)
    (tendsto_scaled_poissonSwitchBridgeEnergyGammaQuadratureDefect hd).1
  have hProfile : TendstoUniformly (fun (N : ℕ) t ↦ (N:ℝ)^(4*d+3)*F N t)
      (fun t ↦ (-b)*J (t/c)) atTop := hU
  have hNorm : Tendsto (fun N : ℕ ↦ ∫ t, |(N:ℝ)^(4*d+3)*F N t-(-b)*J (t/c)|) atTop (𝓝 0) := hI
  obtain ⟨hκ,hK⟩ := positive_tendsto_scaled_kolmogorovDistance_of_uniform_tail_profile
    (4*d+3) P Q hc hDJ.pointwise hProfile (exists_pos_eventually_gammaQuadrature_tail_error_ge_scaled_power hd)
  have hW := tendsto_scaled_integral_abs_of_integrated_profile (4*d+3)
    (Eventually.of_forall hF : ∀ᶠ N in atTop, Integrable (F N)) hDJ.translation.integrable hc hNorm
  simp only [abs_neg,abs_of_pos hb] at hκ hK hW
  obtain ⟨hPos,hNeg⟩ := D.exists_pos_value_both_signs ae_poissonSwitchBridgeEnergyRawLaw_nonneg
    (j:=2*d) (Nat.lt_succ_self _)
  have ⟨t,_,ht⟩ := hPos
  have hL : 0 < ∫ t, |J t| := integral_pos_of_integrable_nonneg_nonzero hDJ.continuous.abs
    hDJ.translation.integrable.abs (fun _ ↦ abs_nonneg _) (abs_ne_zero.mpr ht.ne')
  refine ⟨D,hκ,mul_pos (mul_pos hc hb) hL,hK,?_,?_⟩
  · refine hW.congr fun N ↦ ?_
    rw [toReal_realWassersteinOne_eq_integral_abs_tail_sub P (Q N) (hF N)]
  · exact eventuallyBothSignsTailError_of_profile (4*d+3) P Q (neg_ne_zero.mpr hb.ne') hc hPos hNeg hProfile

end NHBandPoisson.PlanarPoissonSample
