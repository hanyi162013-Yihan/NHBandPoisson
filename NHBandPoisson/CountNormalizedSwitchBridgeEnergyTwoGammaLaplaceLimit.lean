module

public import NHBandPoisson.PoissonSwitchBridgeEnergyTwoGammaLogBiasBounds
public import NHBandPoisson.ScaledLogDifferenceLimit

/-! The sixth-power defect gives an exact, positive N⁻¹¹ Laplace-bias
constant at every fixed positive argument. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2800000 in
theorem tendsto_eleventh_power_mul_log_laplace_sub_log_twoGammaLaplace
    {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^11*(Real.log (poissonSwitchBridgeEnergyLaplace u) -
      Real.log (poissonSwitchBridgeEnergyTwoGammaLaplace u N))) atTop
      (𝓝 (1024*(u*(poissonSwitchVarianceRate/Real.pi^2))^6/130977)) := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  let A := poissonSwitchBridgeEnergyQuadratureSlope
  let B := poissonSwitchBridgeEnergyQuadratureConstant
  let E := poissonSwitchBridgeEnergyQuadratureSixthDefect
  let v := poissonSwitchBridgeSineVariance
  let d (N : ℕ) := poissonSwitchBridgeEnergyQuadratureResolventDenominator N (2*u)
  let M (N : ℕ) := (d N)^2*(1+2*u*v N)
  let C (N : ℕ) := (32*u^6/6)*E N
  let K := 1024*(u*a)^6/130977
  obtain ⟨hA,hB⟩ := tendsto_scaled_poissonSwitchBridgeEnergyQuadratureCoefficients
  have hA₀ : Tendsto A atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using tendsto_lower_power_mul_of_scaled_tendsto (p:=0)
      (by decide : 0<2) hA
  have hB₀ : Tendsto B atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using tendsto_lower_power_mul_of_scaled_tendsto (p:=0)
      (by decide : 0<4) hB
  have hd : Tendsto d atTop (𝓝 1) := by
    simpa only [d,poissonSwitchBridgeEnergyQuadratureResolventDenominator,mul_zero,add_zero] using
      ((hA₀.const_mul (2*u)).const_add 1).add (hB₀.const_mul ((2*u)^2))
  have hv : Tendsto v atTop (𝓝 0) := tendsto_poissonSwitchBridgeSineVariance
  have hM : Tendsto M atTop (𝓝 1) := by
    simpa only [M,mul_zero,add_zero,one_pow,mul_one] using (hd.pow 2).mul ((hv.const_mul (2*u)).const_add 1)
  have hC : Tendsto (fun N : ℕ ↦ (N:ℝ)^11*C N) atTop (𝓝 K) := by
    have h := tendsto_eleventh_power_mul_poissonSwitchBridgeEnergyQuadratureSixthDefect.const_mul (32*u^6/6)
    convert h using 1
    · funext N
      unfold C E
      ring
    · congr 1
      unfold K a
      ring
  have hL : Tendsto (fun N : ℕ ↦ (N:ℝ)^11*(C N/M N)) atTop (𝓝 K) := by
    have h := hC.div hM one_ne_zero
    rw [div_one] at h
    exact h.congr (fun N ↦ by change ((N:ℝ)^11*C N)/M N = _; rw [mul_div_assoc])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hL hC (fun N ↦ ?_) (fun N ↦ ?_)
  · exact mul_le_mul_of_nonneg_left (poissonSwitchBridgeEnergyTwoGammaLogBias_bounds hu N).1 (by positivity)
  · exact mul_le_mul_of_nonneg_left (poissonSwitchBridgeEnergyTwoGammaLogBias_bounds hu N).2 (by positivity)

theorem tendsto_eleventh_power_mul_laplace_sub_twoGammaLaplace {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^11 *
      (poissonSwitchBridgeEnergyLaplace u-poissonSwitchBridgeEnergyTwoGammaLaplace u N)) atTop
      (𝓝 (poissonSwitchBridgeEnergyLaplace u *
        (1024*(u*(poissonSwitchVarianceRate/Real.pi^2))^6/130977))) := by
  have hInv : Tendsto (fun N : ℕ ↦ ((N:ℝ)^11)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [inv_pow,zero_pow (by decide : (11:ℕ) ≠ 0)] using h.pow 11
  refine tendsto_mul_fixed_sub_of_tendsto_mul_log_fixed_sub (poissonSwitchBridgeEnergyLaplace_pos hu)
    (Eventually.of_forall (poissonSwitchBridgeEnergyTwoGammaLaplace_pos hu)) ?_ hInv
    (tendsto_eleventh_power_mul_log_laplace_sub_log_twoGammaLaplace hu)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact pow_ne_zero _ (by exact_mod_cast hN.ne')

theorem tendsto_eleventh_power_mul_normalized_laplace_sub_twoGammaLaplace {u : ℝ} (hu : 0 ≤ u) :
    let v := u/(4/Real.pi)
    Tendsto (fun N : ℕ ↦ (N:ℝ)^11 *
      ((∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)) -
       (∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw N : Measure ℝ)))) atTop
      (𝓝 (poissonSwitchBridgeEnergyLaplace v *
        (1024*(v*(poissonSwitchVarianceRate/Real.pi^2))^6/130977))) := by
  intro v
  simp_rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyTwoGammaLaw hu,
    integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw hu]
  exact tendsto_eleventh_power_mul_laplace_sub_twoGammaLaplace (div_nonneg hu (by positivity))

end NHBandPoisson.PlanarPoissonSample
