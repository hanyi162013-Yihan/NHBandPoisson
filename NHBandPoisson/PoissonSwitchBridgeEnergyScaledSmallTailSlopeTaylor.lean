module

public import NHBandPoisson.PoissonSwitchBridgeEnergyScaledSmallTailSlopeRemainder
public import NHBandPoisson.ReciprocalGaussianGammaFactorSlopeTaylor
public import NHBandPoisson.PoissonSwitchBridgeEnergySmallTailPrefactor

/-! The differentiated scaled series has an expansion to every
fixed order, with the differentiated CDF coefficients. -/

@[expose] public noncomputable section

open Filter Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_poissonSwitchBridgeEnergyScaledSmallTailSlope_taylor_remainder (n : ℕ) :
    let β := poissonSwitchVarianceRate/8
    let K := Real.sqrt (2*poissonSwitchBridgeEnergyLaplaceRootScale)
    let C := 2*Real.sqrt 2/Real.sqrt Real.pi
    let a := reciprocalGaussianGammaTaylorCoefficient β
    Tendsto (fun x : ℝ ↦ (K*poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope x-
      C*(∑ j ∈ Finset.range n, ((j:ℝ)+1)*a (j+1)*x^j))/x^n) (𝓝[>] (0:ℝ))
      (𝓝 (C*(((n:ℝ)+1)*a (n+1)))) := by
  intro β K C a
  let b := poissonSwitchBridgeEnergySmallTailSeriesParameter 0
  let D := reciprocalGaussianGammaFactorSlope b
  let F := poissonSwitchBridgeEnergyScaledSmallTailRealSeriesSlope
  let Z := reciprocalGaussianGammaFactor b 0
  have hb : 0 < b := poissonSwitchBridgeEnergySmallTailSeriesParameter_pos 0
  have hβ : b^2 = β := poissonSwitchBridgeEnergySmallTailSeriesParameter_zero_sq
  have hC : K*Z = C := by
    unfold Z
    rw [reciprocalGaussianGammaFactor_zero hb]
    exact poissonSwitchBridgeEnergySeriesPrefactor
  have hMain := tendsto_reciprocalGaussianGammaFactorSlope_taylor_remainder hb n
  rw [hβ] at hMain
  have h := ((tendsto_div_pow_smallTailSlope_remainder n).add hMain).const_mul K
  rw [zero_add,← mul_assoc,hC] at h
  refine h.congr fun x ↦ ?_
  change K*((F x-D x)/x^n+(D x-Z*(∑ j ∈ Finset.range n, ((j:ℝ)+1)*a (j+1)*x^j))/x^n) = _
  rw [← hC]
  ring

end NHBandPoisson.PlanarPoissonSample
