module

public import NHBandPoisson.PoissonSwitchBridgeEnergyMeanCorrectedLaplace
public import NHBandPoisson.PoissonSwitchBridgeSineVariancePowerTails
public import NHBandPoisson.ScaledLogDifferenceLimit

/-! The normalized log-Laplace difference has an exact inverse-cubic
asymptotic with a positive leading constant at every positive argument. -/

@[expose] public noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem tendsto_cube_mul_log_poissonSwitchBridgeEnergyLaplace_sub_log_meanCorrectedLaplace
    {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^3 * (Real.log (poissonSwitchBridgeEnergyLaplace u) -
      Real.log (poissonSwitchBridgeEnergyMeanCorrectedLaplace u N))) atTop
      (𝓝 ((u*(poissonSwitchVarianceRate/Real.pi^2))^2/3)) := by
  have h := tendsto_scaled_summation_tail_of_sineVariance_power_bounds
    (q := 2) (by decide) (A := u^2) (b := 2*u) (sq_nonneg _) (by positivity)
    (fun k ↦ by
      simpa only [mul_pow] using poissonSwitchBridgeEnergyLaplaceLogDefect_bounds hu k)
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.cast_ofNat] at h
  rw [← mul_pow] at h
  exact h.congr fun N ↦ by rw [log_poissonSwitchBridgeEnergyLaplace_sub_log_meanCorrectedLaplace hu]

theorem tendsto_cube_mul_poissonSwitchBridgeEnergyLaplace_sub_meanCorrectedLaplace
    {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^3 * (poissonSwitchBridgeEnergyLaplace u -
      poissonSwitchBridgeEnergyMeanCorrectedLaplace u N)) atTop
      (𝓝 (poissonSwitchBridgeEnergyLaplace u * ((u*(poissonSwitchVarianceRate/Real.pi^2))^2/3))) := by
  let T := poissonSwitchBridgeEnergyLaplace u
  let P := poissonSwitchBridgeEnergyMeanCorrectedLaplace u
  let c := (u*(poissonSwitchVarianceRate/Real.pi^2))^2/3
  have hP (N : ℕ) : 0 < P N :=
    mul_pos (Real.exp_pos _) (poissonSwitchBridgeEnergyPartialLaplace_pos hu N)
  have hInv : Tendsto (fun N : ℕ ↦ ((N:ℝ)^3)⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun N : ℕ ↦ (N:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [inv_pow, zero_pow (by decide : (3:ℕ) ≠ 0)] using h.pow 3
  have hNZ : ∀ᶠ N : ℕ in atTop, (N:ℝ)^3 ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    exact pow_ne_zero _ (by exact_mod_cast hN.ne')
  have hL : Tendsto (fun N : ℕ ↦ (N:ℝ)^3*(Real.log (P N)-Real.log T)) atTop (𝓝 (-c)) := by
    refine ((tendsto_cube_mul_log_poissonSwitchBridgeEnergyLaplace_sub_log_meanCorrectedLaplace hu).neg).congr
      fun N ↦ ?_
    change -((N:ℝ)^3*(Real.log T-Real.log (P N))) = (N:ℝ)^3*(Real.log (P N)-Real.log T)
    ring
  have h := tendsto_mul_sub_of_tendsto_mul_log_sub (poissonSwitchBridgeEnergyLaplace_pos hu)
    (Eventually.of_forall hP) hNZ hInv hL
  have h' : Tendsto (fun N : ℕ ↦ -((N:ℝ)^3*(P N-T))) atTop (𝓝 (T*c)) := by
    simpa only [mul_neg, neg_neg] using h.neg
  exact h'.congr fun N ↦ by change -((N:ℝ)^3*(P N-T)) = (N:ℝ)^3*(T-P N); ring

end NHBandPoisson.PlanarPoissonSample
