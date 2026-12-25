module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMeanCorrectedTruncation
public import NHBandPoisson.IndependentCenteredShiftTailError
public import NHBandPoisson.PoissonSwitchBridgeEnergyPartialSumDensity

/-! From four modes onward, the mean-corrected Gaussian approximation
has threshold-uniform error bounded by the omitted variance. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 1500000 in
theorem abs_measureReal_poissonCountNormalizedSwitchBridgeEnergy_meanCorrected_truncation_le_invCube
    {N : ℕ} (hN : 4 ≤ N) (x : ℝ) :
    let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
    let QN := (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ)
    |Q.real (Ioi x) - QN.real (Ioi x)| ≤ 17/(3*(N:ℝ)^3) := by
  intro Q QN
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let X := poissonSwitchBridgeEnergyPartialSum N
  let Y (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f - X f
  let c := (4/Real.pi)⁻¹
  let a := poissonSwitchVarianceRate/Real.pi^2
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hY : Measurable Y := continuous_unitIntervalPathEnergy.measurable.sub hX
  have hInd : IndepFun X Y μ := indepFun_poissonSwitchBridgeEnergyPartialSum_remainder N
  have hVar := memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder_le (show 0 < N by omega)
  change MemLp Y 2 μ ∧ variance Y μ ≤ 2*a^2/(3*(N:ℝ)^3) at hVar
  obtain ⟨g, _, _, hLip, hTail⟩ := exists_density_poissonSwitchBridgeEnergyPartialSum_lipschitz hN
  have hL₀ : 0 ≤ 17/(2*a^2) := by positivity
  have hB := abs_measureReal_exceedance_sub_mean_le_of_lipschitz_density
    hX hY hInd hVar.1 hL₀ hLip hTail (x/c)
  dsimp only at hB
  have hE : (fun f ↦ X f+Y f) = unitIntervalPathEnergy := by
    funext f
    unfold Y
    ring
  have hM : (∫ f, Y f ∂μ) = poissonSwitchBridgeEnergyOmittedMean N :=
    integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N
  rw [hE, hM] at hB
  rw [countNormalizedSwitchBridgeEnergyMeanCorrected_tailDifference_eq_unscaled]
  calc
    _ ≤ 17/(2*a^2) * variance Y μ := hB
    _ ≤ 17/(2*a^2) * (2*a^2/(3*(N:ℝ)^3)) :=
      mul_le_mul_of_nonneg_left hVar.2 hL₀
    _ = _ := by
      have hn : (N:ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp [ha.ne', hn]

end NHBandPoisson.PlanarPoissonSample
