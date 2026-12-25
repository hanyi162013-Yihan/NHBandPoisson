module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedLaw
public import NHBandPoisson.PoissonSwitchBridgeSineVariancePowerTails
public import NHBandPoisson.LogOneAddCubicBounds
public import NHBandPoisson.ScaledLogDifferenceLimit

/-! Variance matching removes the quadratic log defect. The cubic
defects give an exact inverse-fifth-power Laplace asymptotic. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyLaplaceCubicDefect (u : ℝ) (k : ℕ) : ℝ :=
  (u*poissonSwitchBridgeSineVariance k)^2 - poissonSwitchBridgeEnergyLaplaceLogDefect u k

theorem poissonSwitchBridgeEnergyLaplaceCubicDefect_bounds {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    (4*u^3/3)*(poissonSwitchBridgeSineVariance k)^3/(1+2*u*poissonSwitchBridgeSineVariance k) ≤
      poissonSwitchBridgeEnergyLaplaceCubicDefect u k ∧
      poissonSwitchBridgeEnergyLaplaceCubicDefect u k ≤ (4*u^3/3)*(poissonSwitchBridgeSineVariance k)^3 := by
  let v := poissonSwitchBridgeSineVariance k
  let x := 2*u*v
  have hv : 0 ≤ v := (poissonSwitchBridgeSineVariance_pos k).le
  have hx : 0 ≤ x := by unfold x; positivity
  have h := log_one_add_cubic_defect_bounds hx
  change (4*u^3/3)*v^3/(1+x) ≤ _ ∧ _ ≤ (4*u^3/3)*v^3
  have he : poissonSwitchBridgeEnergyLaplaceCubicDefect u k =
      (x^2/2-x+Real.log (1+x))/2 := by
    unfold poissonSwitchBridgeEnergyLaplaceCubicDefect poissonSwitchBridgeEnergyLaplaceLogDefect x v
    ring
  have hc : (4*u^3/3)*v^3 = (x^3/3)/2 := by unfold x; ring
  have hp : 0 < 1+x := by positivity
  rw [he,hc]
  constructor
  · have hL : x^3/(3*(1+x))/2 = (x^3/3)/2/(1+x) := by field_simp [hp.ne']
    rw [← hL]
    exact div_le_div_of_nonneg_right h.1 (by norm_num)
  · exact div_le_div_of_nonneg_right h.2 (by norm_num)

theorem poissonSwitchBridgeEnergyMomentMatchedLaplace_pos {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    0 < poissonSwitchBridgeEnergyMomentMatchedLaplace u N :=
  mul_pos (mul_pos (Real.exp_pos _) (poissonSwitchBridgeEnergyPartialLaplace_pos hu N)) (Real.exp_pos _)

theorem log_poissonSwitchBridgeEnergyMomentMatchedLaplace_sub_log_laplace
    {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    Real.log (poissonSwitchBridgeEnergyMomentMatchedLaplace u N) -
      Real.log (poissonSwitchBridgeEnergyLaplace u) =
        ∑' k : ℕ, poissonSwitchBridgeEnergyLaplaceCubicDefect u (N+k) := by
  let v := poissonSwitchBridgeSineVariance
  let d := poissonSwitchBridgeEnergyLaplaceLogDefect u
  have hDef : Summable (fun k : ℕ ↦ d (N+k)) := by
    simpa only [Nat.add_comm N] using (summable_nat_add_iff N).mpr
      (hasSum_poissonSwitchBridgeEnergyLaplaceLogDefect hu).summable
  have hSq : Summable (fun k : ℕ ↦ (u*v (N+k))^2) := by
    refine ((summable_twice_squared_poissonSwitchBridgeSineVariance_tail N).mul_left (u^2/2)).congr fun k ↦ ?_
    change (u^2/2)*(2*v (N+k)^2) = (u*v (N+k))^2
    ring
  have hV : u^2*poissonSwitchBridgeEnergyOmittedVariance N/2 = ∑' k : ℕ, (u*v (N+k))^2 := by
    rw [poissonSwitchBridgeEnergyOmittedVariance_eq_tsum N]
    calc
      _ = (u^2/2)*(∑' k : ℕ, 2*v (N+k)^2) := by ring
      _ = _ := by
        rw [← tsum_mul_left]
        exact tsum_congr fun k ↦ by ring
  have hMeanPos : 0 < poissonSwitchBridgeEnergyMeanCorrectedLaplace u N :=
    mul_pos (Real.exp_pos _) (poissonSwitchBridgeEnergyPartialLaplace_pos hu N)
  unfold poissonSwitchBridgeEnergyMomentMatchedLaplace
  rw [Real.log_mul hMeanPos.ne' (Real.exp_pos _).ne', Real.log_exp, hV]
  change Real.log (poissonSwitchBridgeEnergyMeanCorrectedLaplace u N) + (∑' k : ℕ, (u*v (N+k))^2) -
    Real.log (poissonSwitchBridgeEnergyLaplace u) = ∑' k : ℕ, ((u*v (N+k))^2-d (N+k))
  rw [hSq.tsum_sub hDef, ← log_poissonSwitchBridgeEnergyLaplace_sub_log_meanCorrectedLaplace hu]
  ring

theorem tendsto_fifth_power_mul_log_momentMatchedLaplace_sub_log_laplace {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^5 *
      (Real.log (poissonSwitchBridgeEnergyMomentMatchedLaplace u N) -
        Real.log (poissonSwitchBridgeEnergyLaplace u))) atTop
      (𝓝 (4*(u*(poissonSwitchVarianceRate/Real.pi^2))^3/15)) := by
  have h := tendsto_scaled_summation_tail_of_sineVariance_power_bounds
    (q := 3) (by decide) (A := 4*u^3/3) (b := 2*u) (by positivity) (by positivity)
    (poissonSwitchBridgeEnergyLaplaceCubicDefect_bounds hu)
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat] at h
  have he : 4*u^3/3*(poissonSwitchVarianceRate/Real.pi^2)^3/5 =
      4*(u*(poissonSwitchVarianceRate/Real.pi^2))^3/15 := by ring
  rw [he] at h
  exact h.congr fun N ↦ by rw [log_poissonSwitchBridgeEnergyMomentMatchedLaplace_sub_log_laplace hu]

theorem tendsto_fifth_power_mul_momentMatchedLaplace_sub_laplace {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^5 *
      (poissonSwitchBridgeEnergyMomentMatchedLaplace u N - poissonSwitchBridgeEnergyLaplace u)) atTop
      (𝓝 (poissonSwitchBridgeEnergyLaplace u * (4*(u*(poissonSwitchVarianceRate/Real.pi^2))^3/15))) := by
  have hInv : Tendsto (fun N : ℕ ↦ ((N:ℝ)^5)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [inv_pow, zero_pow (by decide : (5:ℕ) ≠ 0)] using h.pow 5
  refine tendsto_mul_sub_of_tendsto_mul_log_sub (poissonSwitchBridgeEnergyLaplace_pos hu)
    (Eventually.of_forall (poissonSwitchBridgeEnergyMomentMatchedLaplace_pos hu)) ?_ hInv
    (tendsto_fifth_power_mul_log_momentMatchedLaplace_sub_log_laplace hu)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  exact pow_ne_zero _ (by exact_mod_cast hN.ne')

theorem tendsto_fifth_power_mul_normalized_momentMatchedLaplace_sub_laplace {u : ℝ} (hu : 0 ≤ u) :
    let v := u/(4/Real.pi)
    Tendsto (fun N : ℕ ↦ (N:ℝ)^5 *
      ((∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw N : Measure ℝ)) -
        (∫ x, Real.exp (-u*x) ∂(poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)))) atTop
      (𝓝 (poissonSwitchBridgeEnergyLaplace v * (4*(v*(poissonSwitchVarianceRate/Real.pi^2))^3/15))) := by
  intro v
  simp_rw [integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyMomentMatchedLaw,
    integral_exp_neg_mul_poissonCountNormalizedSwitchBridgeEnergyLimitLaw hu]
  exact tendsto_fifth_power_mul_momentMatchedLaplace_sub_laplace (div_nonneg hu (by positivity))

end NHBandPoisson.PlanarPoissonSample
