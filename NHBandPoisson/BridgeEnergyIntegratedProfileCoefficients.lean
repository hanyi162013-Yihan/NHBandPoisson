module

public import NHBandPoisson.IntegratedBridgeEnergyProfileApproximation
public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderFourthDifference

/-! The scaled central-moment differences select exactly one
density derivative for each of the three reference laws. -/

@[expose] public noncomputable section

open Filter
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

private theorem tendsto_cubic_mul_omittedVariance :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^3*poissonSwitchBridgeEnergyOmittedVariance N) atTop
      (𝓝 (2*(poissonSwitchVarianceRate/Real.pi^2)^2/3)) := by
  have h := (tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=2) (by decide)).const_mul 2
  simp only [poissonSwitchBridgeEnergyOmittedVariance_eq_twice_second_powerTail]
  convert h using 1
  · funext N
    norm_num
    ring
  · congr 1
    push_cast
    norm_num
    ring

private theorem tendsto_omittedVariance :
    Tendsto poissonSwitchBridgeEnergyOmittedVariance atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul] using
    tendsto_lower_power_mul_of_scaled_tendsto (p:=0) (by decide : 0<3) tendsto_cubic_mul_omittedVariance

private theorem tendsto_quintic_mul_cubePowerTail :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^5*poissonSwitchBridgeSineVariancePowerTail 3 N) atTop
      (𝓝 ((poissonSwitchVarianceRate/Real.pi^2)^3/5)) :=
  tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=3) (by decide)

private theorem tendsto_seventh_mul_fourthPowerTail :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^7*poissonSwitchBridgeSineVariancePowerTail 4 N) atTop
      (𝓝 ((poissonSwitchVarianceRate/Real.pi^2)^4/7)) :=
  tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=4) (by decide)

theorem tendsto_scaled_bridgeEnergyTailCorrectionCoefficients_dirac (i : Fin 3) :
    let a := poissonSwitchVarianceRate/Real.pi^2
    Tendsto (fun N : ℕ ↦ (N:ℝ)^3*bridgeEnergyTailCorrectionCoefficients N 0 0 0 i) atTop
      (𝓝 (![-a^2/3,0,0] i)) := by
  intro a
  let V := poissonSwitchBridgeEnergyOmittedVariance
  let S := poissonSwitchBridgeSineVariancePowerTail
  fin_cases i
  · change Tendsto (fun N : ℕ ↦ (N:ℝ)^3*(-(V N-0)/2)) atTop (𝓝 (-a^2/3))
    convert tendsto_cubic_mul_omittedVariance.const_mul (-(1/2):ℝ) using 1
    · funext N
      ring
    · congr 1
      unfold a
      ring
  · change Tendsto (fun N : ℕ ↦ (N:ℝ)^3*((8*S 3 N-0)/6)) atTop (𝓝 0)
    have h := (tendsto_lower_power_mul_of_scaled_tendsto (p:=3) (by decide : 3<5)
      tendsto_quintic_mul_cubePowerTail).const_mul (8/6:ℝ)
    rw [mul_zero] at h
    convert h using 1
    funext N
    ring
  · change Tendsto (fun N : ℕ ↦ (N:ℝ)^3*(-(3*(V N)^2+48*S 4 N-0)/24)) atTop (𝓝 0)
    have hV := tendsto_cubic_mul_omittedVariance.mul tendsto_omittedVariance
    have hS := tendsto_lower_power_mul_of_scaled_tendsto (p:=3) (by decide : 3<7)
      tendsto_seventh_mul_fourthPowerTail
    have h := (hV.const_mul (-(3/24):ℝ)).add (hS.const_mul (-(48/24):ℝ))
    simp only [mul_zero,add_zero] at h
    convert h using 1
    funext N
    ring

theorem tendsto_scaled_bridgeEnergyTailCorrectionCoefficients_gaussian (i : Fin 3) :
    let a := poissonSwitchVarianceRate/Real.pi^2
    Tendsto (fun N : ℕ ↦ (N:ℝ)^5*bridgeEnergyTailCorrectionCoefficients N
      (poissonSwitchBridgeEnergyOmittedVariance N) 0 (3*(poissonSwitchBridgeEnergyOmittedVariance N)^2) i)
      atTop (𝓝 (![0,4*a^3/15,0] i)) := by
  intro a
  let V := poissonSwitchBridgeEnergyOmittedVariance
  let S := poissonSwitchBridgeSineVariancePowerTail
  fin_cases i
  · change Tendsto (fun N : ℕ ↦ (N:ℝ)^5*(-(V N-V N)/2)) atTop (𝓝 0)
    simpa only [sub_self,neg_zero,zero_div,mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  · change Tendsto (fun N : ℕ ↦ (N:ℝ)^5*((8*S 3 N-0)/6)) atTop (𝓝 (4*a^3/15))
    convert tendsto_quintic_mul_cubePowerTail.const_mul (8/6:ℝ) using 1
    · funext N
      ring
    · congr 1
      unfold a
      ring
  · change Tendsto (fun N : ℕ ↦ (N:ℝ)^5*(-(3*(V N)^2+48*S 4 N-3*(V N)^2)/24)) atTop (𝓝 0)
    have h := (tendsto_lower_power_mul_of_scaled_tendsto (p:=5) (by decide : 5<7)
      tendsto_seventh_mul_fourthPowerTail).const_mul (-(48/24):ℝ)
    rw [mul_zero] at h
    convert h using 1
    funext N
    ring

theorem tendsto_scaled_bridgeEnergyTailCorrectionCoefficients_shiftedGamma (i : Fin 3) :
    let a := poissonSwitchVarianceRate/Real.pi^2
    Tendsto (fun N : ℕ ↦ (N:ℝ)^7*bridgeEnergyTailCorrectionCoefficients N
      (poissonSwitchBridgeEnergyOmittedVariance N) (8*poissonSwitchBridgeSineVariancePowerTail 3 N)
      (3*(poissonSwitchBridgeEnergyOmittedVariance N)^2+48*poissonSwitchBridgeSineVariancePowerTail 4 N-
        poissonSwitchBridgeEnergyRemainderFourthDifference N) i) atTop (𝓝 (![0,0,-8*a^4/175] i)) := by
  intro a
  let V := poissonSwitchBridgeEnergyOmittedVariance
  let S := poissonSwitchBridgeSineVariancePowerTail
  let Δ := poissonSwitchBridgeEnergyRemainderFourthDifference
  fin_cases i
  · change Tendsto (fun N : ℕ ↦ (N:ℝ)^7*(-(V N-V N)/2)) atTop (𝓝 0)
    simpa only [sub_self,neg_zero,zero_div,mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  · change Tendsto (fun N : ℕ ↦ (N:ℝ)^7*((8*S 3 N-8*S 3 N)/6)) atTop (𝓝 0)
    simpa only [sub_self,zero_div,mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0:ℝ)) atTop (𝓝 0))
  · change Tendsto (fun N : ℕ ↦ (N:ℝ)^7*(-(3*(V N)^2+48*S 4 N-(3*(V N)^2+48*S 4 N-Δ N))/24))
      atTop (𝓝 (-8*a^4/175))
    convert tendsto_seventh_power_mul_poissonSwitchBridgeEnergyRemainderFourthDifference.const_mul
      (-(1/24):ℝ) using 1
    · funext N
      ring
    · congr 1
      unfold a
      ring

end NHBandPoisson.PlanarPoissonSample
