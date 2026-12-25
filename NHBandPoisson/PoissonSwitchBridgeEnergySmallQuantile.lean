module

public import NHBandPoisson.RealProbabilityQuantileLowerTail
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTail
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailFirstCorrection

/-! The small-energy tail and its first correction give two
terms of the lower quantile of the bridge energy. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem smallEnergy_quantile_asymptotics {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {β : ℝ} (hβ : 0 < β)
    (hNonneg : ∀ᵐ x ∂μ, 0 ≤ x) (hAtom : ∀ x, μ {x} = 0)
    (hPos : ∀ x > 0, 0 < μ.real (Iic x))
    (hTail : Tendsto (fun x : ℝ ↦ Real.exp (β/x)*μ.real (Iic x)) (𝓝[>] (0:ℝ))
      (𝓝 (2*Real.sqrt 2/Real.sqrt Real.pi)))
    (hSlope : Tendsto (fun x : ℝ ↦ (Real.exp (β/x)*μ.real (Iic x)-2*Real.sqrt 2/Real.sqrt Real.pi)/x)
      (𝓝[>] (0:ℝ)) (𝓝 (-(3/(16*β))*(2*Real.sqrt 2/Real.sqrt Real.pi)))) :
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    let Q := realProbabilityQuantile μ
    Tendsto (fun u : ℝ ↦ β/Q u+Real.log u) (𝓝[>] (0:ℝ)) (𝓝 (Real.log C)) ∧
    Tendsto (fun u : ℝ ↦ (Q u-β/Real.log (C/u))*(Real.log (C/u))^3)
      (𝓝[>] (0:ℝ)) (𝓝 (3*β/16)) := by
  intro C Q
  have hC : 0 < C := by unfold C; positivity
  have hCont : Continuous (cdf μ : ℝ → ℝ) := continuous_cdf_of_singletons_null μ hAtom
  have hZero : cdf μ 0 = 0 := cdf_zero_of_ae_nonneg_of_no_atom_at_zero hNonneg (hAtom _)
  have hP (x : ℝ) (hx : 0 < x) : 0 < cdf μ x := by rw [cdf_eq_real]; exact hPos x hx
  refine ⟨tendsto_reciprocal_quantile_add_log_of_smallTailPrefactor hC hCont hZero hP hTail,?_⟩
  have h := tendsto_quantile_cubic_log_correction_of_smallTail hC hCont hZero hP hTail hSlope
  change Tendsto _ _ (𝓝 (-((-(3/(16*β))*C)/C)*β^2)) at h
  have he : -((-(3/(16*β))*C)/C)*β^2 = 3*β/16 := by field_simp [hC.ne',hβ.ne']
  rw [he] at h
  exact h

theorem poissonSwitchBridgeEnergyRawLaw_small_quantile_asymptotics :
    let β := poissonSwitchVarianceRate/8
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    let Q := realProbabilityQuantile poissonSwitchBridgeEnergyRawLaw
    Tendsto (fun u : ℝ ↦ β/Q u+Real.log u) (𝓝[>] (0:ℝ)) (𝓝 (Real.log C)) ∧
    Tendsto (fun u : ℝ ↦ (Q u-β/Real.log (C/u))*(Real.log (C/u))^3)
      (𝓝[>] (0:ℝ)) (𝓝 (3*β/16)) := by
  apply smallEnergy_quantile_asymptotics (by positivity [poissonSwitchVarianceRate_pos])
    ae_poissonSwitchBridgeEnergyRawLaw_nonneg measure_poissonSwitchBrownianBridgeEnergy_singleton
    (fun _ hx ↦ measureReal_poissonSwitchBridgeEnergyRawLaw_Iic_pos hx)
  · simpa only [div_div] using tendsto_exp_mul_measureReal_poissonSwitchBridgeEnergyRawLaw_Iic
  · exact tendsto_poissonSwitchBridgeEnergyRawLaw_Iic_firstCorrection

theorem poissonCountNormalizedSwitchBridgeEnergyLimitLaw_small_quantile_asymptotics :
    let β := poissonSwitchVarianceRate/(8*(4/Real.pi))
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    let Q := realProbabilityQuantile poissonCountNormalizedSwitchBridgeEnergyLimitLaw
    Tendsto (fun u : ℝ ↦ β/Q u+Real.log u) (𝓝[>] (0:ℝ)) (𝓝 (Real.log C)) ∧
    Tendsto (fun u : ℝ ↦ (Q u-β/Real.log (C/u))*(Real.log (C/u))^3)
      (𝓝[>] (0:ℝ)) (𝓝 (3*β/16)) := by
  apply smallEnergy_quantile_asymptotics (by positivity [poissonSwitchVarianceRate_pos])
    ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
    measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton
    (fun _ hx ↦ measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_pos hx)
  · simpa only [div_div] using tendsto_exp_mul_measureReal_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic
  · exact tendsto_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_Iic_firstCorrection

end NHBandPoisson.PlanarPoissonSample
