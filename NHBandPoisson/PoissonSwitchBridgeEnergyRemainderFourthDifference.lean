module

public import NHBandPoisson.PoissonSwitchBridgeEnergyCenteredFourthMoment
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaMoments

/-! The fourth central moments differ by the fourth cumulants.
Their scaled difference has an exact positive limit. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyRemainderFourthDifference (N : ℕ) : ℝ :=
  48*(poissonSwitchBridgeSineVariancePowerTail 4 N-
    (poissonSwitchBridgeSineVariancePowerTail 3 N)^2/poissonSwitchBridgeSineVariancePowerTail 2 N)

theorem integral_fourth_poissonSwitchBridgeEnergy_remainder_sub_shiftedGamma (N : ℕ) :
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let D (f : C(unitInterval, ℝ)) := unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f-
      poissonSwitchBridgeEnergyOmittedMean N
    let R := (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw N : Measure ℝ)
    (∫ f, (D f)^4 ∂μ)-(∫ x, (x-poissonSwitchBridgeEnergyOmittedMean N)^4 ∂R) =
      poissonSwitchBridgeEnergyRemainderFourthDifference N := by
  intro μ D R
  rw [integral_fourth_poissonSwitchBridgeEnergy_centered_remainder,
    (poissonSwitchBridgeEnergyShiftedGammaRemainderLaw_moments N).2.2.2]
  let α := poissonSwitchBridgeEnergyGammaShape N
  let θ := poissonSwitchBridgeEnergyGammaScale N
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let S := poissonSwitchBridgeSineVariancePowerTail
  obtain ⟨_,h₂,_,h₄⟩ := poissonSwitchBridgeEnergyGamma_parameters N
  change α*θ^2 = V at h₂
  change α*θ^4 = 8*(S 3 N)^2/S 2 N at h₄
  have he : V*θ^2 = α*θ^4 := by rw [← h₂]; ring
  change (3*V^2+48*S 4 N)-(3*V^2+6*V*θ^2) = 48*(S 4 N-(S 3 N)^2/S 2 N)
  rw [mul_assoc 6 V,he,h₄]
  ring

theorem tendsto_seventh_power_mul_poissonSwitchBridgeEnergyRemainderFourthDifference :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^7*poissonSwitchBridgeEnergyRemainderFourthDifference N) atTop
      (𝓝 (192*(poissonSwitchVarianceRate/Real.pi^2)^4/175)) := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  let S := poissonSwitchBridgeSineVariancePowerTail
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have h₂ : Tendsto (fun N : ℕ ↦ (N:ℝ)^3*S 2 N) atTop (𝓝 (a^2/3)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=2) (by decide)
  have h₃ : Tendsto (fun N : ℕ ↦ (N:ℝ)^5*S 3 N) atTop (𝓝 (a^3/5)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=3) (by decide)
  have h₄ : Tendsto (fun N : ℕ ↦ (N:ℝ)^7*S 4 N) atTop (𝓝 (a^4/7)) :=
    tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=4) (by decide)
  have h := (h₄.sub ((h₃.pow 2).div h₂ (by positivity : a^2/3 ≠ 0))).const_mul (48:ℝ)
  have he : 48*(a^4/7-(a^3/5)^2/(a^2/3)) = 192*a^4/175 := by
    field_simp [ha.ne']
    ring
  rw [he] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hs : S 2 N ≠ 0 := (poissonSwitchBridgeSineVariancePowerTail_pos (q:=2) (by decide) N).ne'
  change 48*((N:ℝ)^7*S 4 N - (((N:ℝ)^5*S 3 N)^2)/((N:ℝ)^3*S 2 N)) =
    (N:ℝ)^7*(48*(S 4 N-(S 3 N)^2/S 2 N))
  field_simp [hn,hs] <;> ring

end NHBandPoisson.PlanarPoissonSample
