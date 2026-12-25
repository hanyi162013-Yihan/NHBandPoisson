module

public import NHBandPoisson.PoissonSwitchBridgeEnergyShiftedGammaLogDefect

/-! The remaining quartic defects have different leading
coefficients, giving an exact inverse-seventh-power Laplace bias. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem poissonSwitchBridgeEnergyGammaScale_le_two_sineVariance (N : ℕ) :
    poissonSwitchBridgeEnergyGammaScale N ≤ 2*poissonSwitchBridgeSineVariance N := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  let v := poissonSwitchBridgeSineVariance
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hv (k : ℕ) : 0 ≤ v k := (poissonSwitchBridgeSineVariance_pos k).le
  have hm (k : ℕ) : v (N+k) ≤ v N := by
    unfold v
    rw [poissonSwitchBridgeSineVariance_eq_div_sq,poissonSwitchBridgeSineVariance_eq_div_sq]
    exact div_le_div_of_nonneg_left ha.le (by positivity) (pow_le_pow_left₀ (by positivity)
      (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]) 2)
  have h₂ := summable_poissonSwitchBridgeSineVariance_pow_tail (q:=2) (by decide) N
  have h₃ := summable_poissonSwitchBridgeSineVariance_pow_tail (q:=3) (by decide) N
  have h := h₃.tsum_le_tsum (fun k ↦ (show (v (N+k))^3 = v (N+k)*(v (N+k))^2 by ring).le.trans
    (mul_le_mul_of_nonneg_right (hm k) (sq_nonneg _))) (h₂.mul_left (v N))
  rw [tsum_mul_left] at h
  unfold poissonSwitchBridgeEnergyGammaScale
  refine (div_le_iff₀ (poissonSwitchBridgeSineVariancePowerTail_pos (q:=2) (by decide) N)).mpr ?_
  change 2*(∑' k : ℕ, (v (N+k))^3) ≤ (2*v N)*(∑' k : ℕ, (v (N+k))^2)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem tendsto_poissonSwitchBridgeEnergyGammaScale :
    Tendsto poissonSwitchBridgeEnergyGammaScale atTop (𝓝 0) := by
  have h : Tendsto (fun N ↦ 2*poissonSwitchBridgeSineVariance N) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_poissonSwitchBridgeSineVariance.const_mul (2:ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun N ↦ (poissonSwitchBridgeEnergyGammaScale_pos N).le)
    poissonSwitchBridgeEnergyGammaScale_le_two_sineVariance

set_option maxHeartbeats 2000000 in
theorem tendsto_seventh_power_mul_shiftedGamma_quarticDefect {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^7*poissonSwitchBridgeEnergyGammaShape N *
      logOneAddQuarticDefect (u*poissonSwitchBridgeEnergyGammaScale N))
      atTop (𝓝 (6*(u*(poissonSwitchVarianceRate/Real.pi^2))^4/25)) := by
  let a := poissonSwitchVarianceRate/Real.pi^2
  let S := poissonSwitchBridgeSineVariancePowerTail
  let α := poissonSwitchBridgeEnergyGammaShape
  let θ := poissonSwitchBridgeEnergyGammaScale
  let U (N : ℕ) := (N:ℝ)^7*(α N*(u*θ N)^4/4)
  let C := 6*(u*a)^4/25
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have h₂ : Tendsto (fun N : ℕ ↦ (N:ℝ)^3*S 2 N) atTop (𝓝 (a^2/3)) := by
    exact tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=2) (by decide)
  have h₃ : Tendsto (fun N : ℕ ↦ (N:ℝ)^5*S 3 N) atTop (𝓝 (a^3/5)) := by
    exact tendsto_scaled_poissonSwitchBridgeSineVariancePowerTail (q:=3) (by decide)
  have hUp : Tendsto U atTop (𝓝 C) := by
    have h := (((h₃.pow 2).div h₂ (by positivity : a^2/3 ≠ 0)).const_mul (2*u^4)).congr
      (f₂ := fun N : ℕ ↦ (2*u^4)*(((N:ℝ)^5*S 3 N)^2/((N:ℝ)^3*S 2 N))) (fun _ ↦ rfl)
    have hC : (2*u^4)*((a^3/5)^2/(a^2/3)) = C := by unfold C; field_simp [ha.ne']; ring
    rw [hC] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hn
    have hn₀ : 0 < (N:ℝ) := by exact_mod_cast hn
    have hS : 0 < S 2 N := poissonSwitchBridgeSineVariancePowerTail_pos (by decide) N
    have hP := (poissonSwitchBridgeEnergyGamma_parameters N).2.2.2
    change α N*(θ N)^4 = 8*(S 3 N)^2/S 2 N at hP
    unfold U
    rw [show α N*(u*θ N)^4 = u^4*(α N*(θ N)^4) by ring, hP]
    field_simp [hn₀.ne',hS.ne'] <;> ring
  have hDen : Tendsto (fun N ↦ 1+u*θ N) atTop (𝓝 1) := by
    simpa using (tendsto_poissonSwitchBridgeEnergyGammaScale.const_mul u).const_add 1
  have hLow : Tendsto (fun N ↦ U N/(1+u*θ N)) atTop (𝓝 C) := by
    have h := (hUp.div hDen one_ne_zero).congr (f₂ := fun N ↦ U N/(1+u*θ N)) (fun _ ↦ rfl)
    simpa only [div_one] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hLow hUp ?_ ?_
  · intro N
    have hα : 0 < α N := poissonSwitchBridgeEnergyGammaShape_pos N
    have hθ : 0 < θ N := poissonSwitchBridgeEnergyGammaScale_pos N
    have h := (log_one_add_quartic_defect_bounds (show 0 ≤ u*θ N by positivity)).1
    change (u*θ N)^4/(4*(1+u*θ N)) ≤ logOneAddQuarticDefect (u*θ N) at h
    exact (show U N/(1+u*θ N) = (N:ℝ)^7*α N*((u*θ N)^4/(4*(1+u*θ N))) by
      unfold U
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring).le.trans (mul_le_mul_of_nonneg_left h (by positivity))
  · intro N
    have hα : 0 < α N := poissonSwitchBridgeEnergyGammaShape_pos N
    have hθ : 0 < θ N := poissonSwitchBridgeEnergyGammaScale_pos N
    have h := (log_one_add_quartic_defect_bounds (show 0 ≤ u*θ N by positivity)).2
    change logOneAddQuarticDefect (u*θ N) ≤ (u*θ N)^4/4 at h
    exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N:ℝ)^7*α N)).trans_eq
      (by unfold U; ring)

theorem tendsto_seventh_power_mul_log_laplace_sub_log_shiftedGammaLaplace {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^7*(Real.log (poissonSwitchBridgeEnergyLaplace u) -
      Real.log (poissonSwitchBridgeEnergyShiftedGammaLaplace u N))) atTop
      (𝓝 (8*(u*(poissonSwitchVarianceRate/Real.pi^2))^4/175)) := by
  let b := (u*(poissonSwitchVarianceRate/Real.pi^2))^4
  have h := (tendsto_seventh_power_mul_switchBridgeEnergy_modeQuarticDefect_tail hu).sub
    (tendsto_seventh_power_mul_shiftedGamma_quarticDefect hu)
  change Tendsto _ _ (𝓝 (2*b/7-6*b/25)) at h
  rw [show 2*b/7-6*b/25 = 8*b/175 by ring] at h
  refine h.congr fun N ↦ ?_
  rw [log_poissonSwitchBridgeEnergyLaplace_sub_log_shiftedGammaLaplace hu]
  ring

theorem tendsto_seventh_power_mul_laplace_sub_shiftedGammaLaplace {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^7 *
      (poissonSwitchBridgeEnergyLaplace u-poissonSwitchBridgeEnergyShiftedGammaLaplace u N)) atTop
      (𝓝 (poissonSwitchBridgeEnergyLaplace u * (8*(u*(poissonSwitchVarianceRate/Real.pi^2))^4/175))) := by
  have hInv : Tendsto (fun N : ℕ ↦ ((N:ℝ)^7)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [inv_pow, zero_pow (by decide : (7:ℕ) ≠ 0)] using h.pow 7
  refine tendsto_mul_fixed_sub_of_tendsto_mul_log_fixed_sub (poissonSwitchBridgeEnergyLaplace_pos hu)
    (Eventually.of_forall (poissonSwitchBridgeEnergyShiftedGammaLaplace_pos hu)) ?_ hInv
    (tendsto_seventh_power_mul_log_laplace_sub_log_shiftedGammaLaplace hu)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact pow_ne_zero _ (by exact_mod_cast hN.ne')

theorem tendsto_seventh_power_mul_normalized_laplace_sub_shiftedGammaLaplace {u : ℝ} (hu : 0 ≤ u) :
    let v := u/(4/Real.pi)
    Tendsto (fun N : ℕ ↦ (N:ℝ)^7 *
      ((∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)) -
        (∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw N : Measure ℝ)))) atTop
      (𝓝 (poissonSwitchBridgeEnergyLaplace v * (8*(v*(poissonSwitchVarianceRate/Real.pi^2))^4/175))) := by
  intro v
  simp_rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyShiftedGammaLaw hu,
    integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw hu]
  exact tendsto_seventh_power_mul_laplace_sub_shiftedGammaLaplace (div_nonneg hu (by positivity))

end NHBandPoisson.PlanarPoissonSample
