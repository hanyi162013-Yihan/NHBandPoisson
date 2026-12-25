module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaExactTail
public import NHBandPoisson.PoissonSwitchBridgeEnergyProfilesFromComparison

/-! The two-node gamma approximation has the same sharp signed
eleventh-power limit uniformly and in the integral over thresholds. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 4200000 in
theorem exists_eleventh_power_twoGamma_tail_profiles :
    let c := (4/Real.pi)⁻¹
    let a := poissonSwitchVarianceRate/Real.pi^2
    let b := -(1024*a^6/130977)
    let F (N : ℕ) (x : ℝ) :=
      (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x)-
      (poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw N : Measure ℝ).real (Ioi x)
    ∃ D : RealDensityDerivativeChain (poissonSwitchBridgeEnergyRawLaw : Measure ℝ) 5,
      (∀ N, Integrable (F N)) ∧
      TendstoUniformly (fun (N : ℕ) x ↦ (N:ℝ)^11*F N x) (fun x ↦ b*D.value 5 (x/c)) atTop ∧
      Tendsto (fun N : ℕ ↦ ∫ x, |(N:ℝ)^11*F N x-b*D.value 5 (x/c)|) atTop (𝓝 0) := by
  intro c a b F
  let q (N : ℕ) := -((32/6 : ℝ)*poissonSwitchBridgeEnergyQuadratureSixthDefect N)
  have hc : 0 < c := by unfold c; positivity
  have hA : Tendsto (fun N : ℕ ↦ (N:ℝ)^11*q N) atTop (𝓝 b) := by
    have h := tendsto_eleventh_power_mul_poissonSwitchBridgeEnergyQuadratureSixthDefect.const_mul (-(32/6:ℝ))
    change Tendsto (fun N : ℕ ↦ -(32/6:ℝ)*((N:ℝ)^11*poissonSwitchBridgeEnergyQuadratureSixthDefect N))
      atTop (𝓝 (-(32/6:ℝ)*(64*a^6/43659))) at h
    rw [show -(32/6:ℝ)*(64*a^6/43659) = b by unfold b; ring] at h
    exact h.congr fun N ↦ by unfold q; ring
  obtain ⟨D,hU,hL⟩ := exists_scaled_switchBridgeEnergy_tail_profiles_of_exact_comparison 5 11 hc
    poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw F q
    ae_poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw_nonneg
    (fun N ↦ (integrable_id_and_mean_poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw_le N).1)
    tendsto_mean_poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw hA
    measureReal_poissonCountNormalizedSwitchBridgeEnergy_sub_twoGammaLaw
  refine ⟨D,fun N ↦ ?_,hU,hL⟩
  exact integrable_normalized_tail_sub_with_remainder N (poissonSwitchBridgeEnergyTwoGammaRemainderLaw N)
    (ae_poissonSwitchBridgeEnergyTwoGammaRemainderLaw_nonneg N)
    (integrable_id_poissonSwitchBridgeEnergyTwoGammaRemainderLaw N)

end NHBandPoisson.PlanarPoissonSample
