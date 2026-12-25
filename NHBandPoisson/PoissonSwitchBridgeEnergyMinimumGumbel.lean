module

public import NHBandPoisson.ReciprocalMinimumGumbelCorrection
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailFirstCorrection
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTail

/-! Independently repeated bridge energies have the standard Gumbel
limit for their centered reciprocal minimum. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem ae_pos_of_ae_nonneg_of_no_atom_at_zero {μ : Measure ℝ}
    (hNonneg : ∀ᵐ x ∂μ, 0 ≤ x) (hAtom : μ {0} = 0) : ∀ᵐ x ∂μ, 0 < x := by
  have hNe : ∀ᵐ x ∂μ, x ≠ 0 := compl_mem_ae_iff.mpr hAtom
  filter_upwards [hNonneg,hNe] with x hx hNe
  exact lt_of_le_of_ne hx hNe.symm

theorem tendsto_poissonSwitchBridgeEnergyRawLaw_centeredReciprocalMinimum :
    let β := poissonSwitchVarianceRate/8
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (centeredReciprocalMinimumLaw poissonSwitchBridgeEnergyRawLaw β C)
      atTop (𝓝 standardGumbelLaw) := by
  intro β C
  apply tendsto_centeredReciprocalMinimumLaw
    (ae_pos_of_ae_nonneg_of_no_atom_at_zero ae_poissonSwitchBridgeEnergyRawLaw_nonneg
      (measure_poissonSwitchBrownianBridgeEnergy_singleton 0))
    measure_poissonSwitchBrownianBridgeEnergy_singleton
    (by unfold β; positivity [poissonSwitchVarianceRate_pos]) (by unfold C; positivity)
  simpa only [β,C,div_div] using tendsto_exp_mul_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic

theorem tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_centeredReciprocalMinimum :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (centeredReciprocalMinimumLaw poissonCountNormalizedSwitchBridgeEnergyLimitLaw β C)
      atTop (𝓝 standardGumbelLaw) := by
  intro β C
  apply tendsto_centeredReciprocalMinimumLaw
    (ae_pos_of_ae_nonneg_of_no_atom_at_zero ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
      (measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton 0))
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton
    (by unfold β; positivity [poissonSwitchVarianceRate_pos]) (by unfold C; positivity)
  simpa only [β,C,div_div] using tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic


private theorem tendsto_bridgeEnergy_centeredReciprocalMinimum_firstCorrection {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {β : ℝ} (hβ : 0 < β)
    (hNonneg : ∀ᵐ x ∂μ, 0 ≤ x) (hAtom : ∀ x, μ {x} = 0)
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*μ.real (Iic x)) (𝓝[>] (0:ℝ))
      (𝓝 (2*Real.sqrt 2/Real.sqrt Real.pi)))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*μ.real (Iic x)-2*Real.sqrt 2/Real.sqrt Real.pi)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (-(3/(16*β))*(2*Real.sqrt 2/Real.sqrt Real.pi)))) (t : ℝ) :
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    Tendsto (fun W : ℕ ↦ (t+Real.log (C*(W:ℝ)))*
      ((centeredReciprocalMinimumLaw μ β C W : Measure ℝ).real (Iic t)-Real.exp (-Real.exp (-t)))) atTop
      (𝓝 ((3/16)*Real.exp (-t)*Real.exp (-Real.exp (-t)))) := by
  intro C
  have hC : 0 < C := by unfold C; positivity
  have h := tendsto_scaled_real_centeredReciprocalMinimumLaw_Iic_sub_gumbel
    (ae_pos_of_ae_nonneg_of_no_atom_at_zero hNonneg (hAtom 0)) hAtom hβ hC hTail hSlope t
  change Tendsto _ _ (𝓝 (-(β*Real.exp (-t)/C*(-(3/(16*β))*C))*Real.exp (-Real.exp (-t)))) at h
  have he : -(β*Real.exp (-t)/C*(-(3/(16*β))*C))*Real.exp (-Real.exp (-t)) =
      (3/16)*Real.exp (-t)*Real.exp (-Real.exp (-t)) := by
    field_simp [hC.ne',hβ.ne']
  rw [he] at h
  exact h

theorem tendsto_poissonSwitchBridgeEnergyRawLaw_centeredReciprocalMinimum_firstCorrection (t : ℝ) :
    let β := poissonSwitchVarianceRate/8
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    let P := centeredReciprocalMinimumLaw poissonSwitchBridgeEnergyRawLaw β C
    Tendsto (fun W : ℕ ↦ (t+Real.log (C*(W:ℝ)))*
      ((P W : Measure ℝ).real (Iic t)-Real.exp (-Real.exp (-t)))) atTop
      (𝓝 ((3/16)*Real.exp (-t)*Real.exp (-Real.exp (-t)))) := by
  apply tendsto_bridgeEnergy_centeredReciprocalMinimum_firstCorrection (by positivity [poissonSwitchVarianceRate_pos])
    ae_poissonSwitchBridgeEnergyRawLaw_nonneg measure_poissonSwitchBrownianBridgeEnergy_singleton
  · simpa only [div_div] using tendsto_exp_mul_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic
  · exact tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_firstCorrection

theorem tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_centeredReciprocalMinimum_firstCorrection (t : ℝ) :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    let P := centeredReciprocalMinimumLaw poissonCountNormalizedSwitchBridgeEnergyLimitLaw β C
    Tendsto (fun W : ℕ ↦ (t+Real.log (C*(W:ℝ)))*
      ((P W : Measure ℝ).real (Iic t)-Real.exp (-Real.exp (-t)))) atTop
      (𝓝 ((3/16)*Real.exp (-t)*Real.exp (-Real.exp (-t)))) := by
  apply tendsto_bridgeEnergy_centeredReciprocalMinimum_firstCorrection (by positivity [poissonSwitchVarianceRate_pos])
    ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton
  · simpa only [div_div] using tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic
  · exact tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_firstCorrection

end NHBandPoisson.PlanarPoissonSample
