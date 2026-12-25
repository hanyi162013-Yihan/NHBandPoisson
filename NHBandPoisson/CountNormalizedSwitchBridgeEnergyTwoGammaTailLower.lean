module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaLaplaceLimit
public import NHBandPoisson.SwitchProfileEnergyLaplaceLimit
public import NHBandPoisson.LaplaceTestTailBound

/-! The nonzero eleventh-power Laplace bias forces a threshold
error of at least the same order. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem exists_pos_eventually_twoGamma_tail_error_ge_eleventh_power :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, ∃ x : ℝ,
      d/(N:ℝ)^11 <
        |(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ).real (Ioi x) -
          (poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw N : Measure ℝ).real (Ioi x)| := by
  let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
  let P (N : ℕ) := (poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw N : Measure ℝ)
  let u := 4/Real.pi
  let a := poissonSwitchVarianceRate/Real.pi^2
  let L (ν : Measure ℝ) := ∫ x, Real.exp (-u*x) ∂ν
  let κ := poissonSwitchBridgeEnergyLaplace 1*(1024*a^6/130977)
  have hu : 0 < u := by unfold u; positivity
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hκ : 0 < κ := mul_pos (poissonSwitchBridgeEnergyLaplace_pos zero_le_one) (by positivity)
  refine ⟨κ/2,half_pos hκ,?_⟩
  have hT : Tendsto (fun N : ℕ ↦ (N:ℝ)^11*(L Q-L (P N))) atTop (𝓝 κ) := by
    have h := tendsto_eleventh_power_mul_normalized_laplace_sub_twoGammaLaplace hu.le
    dsimp only at h
    change Tendsto (fun N : ℕ ↦ (N:ℝ)^11*(L Q-L (P N))) atTop
      (𝓝 (poissonSwitchBridgeEnergyLaplace (u/u)*(1024*(u/u*a)^6/130977))) at h
    simpa only [div_self hu.ne',one_mul,κ] using h
  filter_upwards [hT.eventually (lt_mem_nhds (half_lt_self hκ)),eventually_gt_atTop (0:ℕ)] with N hN hn₀
  by_contra! h
  have hh : |L Q-L (P N)| ≤ (κ/2)/(N:ℝ)^11 :=
    abs_integral_exp_neg_mul_sub_le_of_uniform_tail Q (P N)
      ae_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_nonneg
      (ae_poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw_nonneg N) hu h
  have hn : 0 < (N:ℝ)^11 := pow_pos (by exact_mod_cast hn₀) _
  have hLe := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hn.le
  rw [mul_div_cancel₀ _ hn.ne'] at hLe
  exact hN.not_ge hLe

end NHBandPoisson.PlanarPoissonSample
