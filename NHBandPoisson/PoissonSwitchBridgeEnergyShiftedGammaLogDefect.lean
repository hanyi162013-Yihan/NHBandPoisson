module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyShiftedGammaLaw
public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyMomentMatchedLaplace

/-! The cubic log terms cancel for the shifted gamma remainder.
The remaining discrepancy is a difference of quartic log defects. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def logOneAddQuarticDefect (x : ℝ) : ℝ :=
  x^3/3-x^2/2+x-Real.log (1+x)

def poissonSwitchBridgeEnergyModeQuarticDefect (u : ℝ) (k : ℕ) : ℝ :=
  (4*u^3/3)*(poissonSwitchBridgeSineVariance k)^3 -
    poissonSwitchBridgeEnergyLaplaceCubicDefect u k

theorem poissonSwitchBridgeEnergyModeQuarticDefect_bounds {u : ℝ} (hu : 0 ≤ u) (k : ℕ) :
    (2*u^4)*(poissonSwitchBridgeSineVariance k)^4/(1+2*u*poissonSwitchBridgeSineVariance k) ≤
      poissonSwitchBridgeEnergyModeQuarticDefect u k ∧
      poissonSwitchBridgeEnergyModeQuarticDefect u k ≤ (2*u^4)*(poissonSwitchBridgeSineVariance k)^4 := by
  let v := poissonSwitchBridgeSineVariance k
  let x := 2*u*v
  have hv : 0 < v := poissonSwitchBridgeSineVariance_pos k
  have hx : 0 ≤ x := by unfold x; positivity
  have h := log_one_add_quartic_defect_bounds hx
  have he : poissonSwitchBridgeEnergyModeQuarticDefect u k = logOneAddQuarticDefect x/2 := by
    unfold poissonSwitchBridgeEnergyModeQuarticDefect poissonSwitchBridgeEnergyLaplaceCubicDefect
      poissonSwitchBridgeEnergyLaplaceLogDefect logOneAddQuarticDefect x v
    ring
  have hE : 2*u^4*v^4 = (x^4/4)/2 := by unfold x; ring
  have hB : x^4/(4*(1+x))/2 = (x^4/4)/2/(1+x) := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  change (2*u^4)*v^4/(1+x) ≤ _ ∧ _ ≤ (2*u^4)*v^4
  rw [he,hE,← hB]
  exact ⟨div_le_div_of_nonneg_right h.1 (by norm_num), div_le_div_of_nonneg_right h.2 (by norm_num)⟩

theorem poissonSwitchBridgeEnergyShiftedGammaLaplace_pos {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    0 < poissonSwitchBridgeEnergyShiftedGammaLaplace u N :=
  mul_pos (poissonSwitchBridgeEnergyPartialLaplace_pos hu N) (Real.exp_pos _)

private theorem summable_poissonSwitchBridgeEnergyLaplaceCubicDefect_tail {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    Summable (fun k : ℕ ↦ poissonSwitchBridgeEnergyLaplaceCubicDefect u (N+k)) := by
  have h := (summable_poissonSwitchBridgeSineVariance_pow_tail (q := 3) (by decide) N).mul_left (4*u^3/3)
  refine h.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ (poissonSwitchBridgeEnergyLaplaceCubicDefect_bounds hu _).2)
  exact (div_nonneg (by positivity [poissonSwitchBridgeSineVariance_pos (N+k)])
    (by positivity [poissonSwitchBridgeSineVariance_pos (N+k)])).trans
      (poissonSwitchBridgeEnergyLaplaceCubicDefect_bounds hu (N+k)).1

theorem log_poissonSwitchBridgeEnergyLaplace_sub_log_shiftedGammaLaplace
    {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    Real.log (poissonSwitchBridgeEnergyLaplace u) -
      Real.log (poissonSwitchBridgeEnergyShiftedGammaLaplace u N) =
        (∑' k : ℕ, poissonSwitchBridgeEnergyModeQuarticDefect u (N+k)) -
          poissonSwitchBridgeEnergyGammaShape N *
            logOneAddQuarticDefect (u*poissonSwitchBridgeEnergyGammaScale N) := by
  let θ := poissonSwitchBridgeEnergyGammaScale N
  let α := poissonSwitchBridgeEnergyGammaShape N
  let δ := poissonSwitchBridgeEnergyGammaShift N
  let m := poissonSwitchBridgeEnergyOmittedMean N
  let V := poissonSwitchBridgeEnergyOmittedVariance N
  let S := poissonSwitchBridgeSineVariancePowerTail 3 N
  obtain ⟨hm,hV,hC,_⟩ := poissonSwitchBridgeEnergyGamma_parameters N
  have hG : Real.log (poissonSwitchBridgeEnergyShiftedGammaLaplace u N) -
      Real.log (poissonSwitchBridgeEnergyMomentMatchedLaplace u N) =
        -(4*u^3/3)*S + α*logOneAddQuarticDefect (u*θ) := by
    unfold poissonSwitchBridgeEnergyShiftedGammaLaplace poissonSwitchBridgeEnergyMomentMatchedLaplace
      poissonSwitchBridgeEnergyMeanCorrectedLaplace
    have hp := (poissonSwitchBridgeEnergyPartialLaplace_pos hu N).ne'
    rw [Real.log_mul hp (Real.exp_pos _).ne',
      Real.log_mul (mul_pos (Real.exp_pos _) (poissonSwitchBridgeEnergyPartialLaplace_pos hu N)).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (Real.exp_pos _).ne' hp, Real.log_exp, Real.log_exp, Real.log_exp, ← hm, ← hV]
    change _ = -(4*u^3/3)*S + α*logOneAddQuarticDefect (u*θ)
    have hC' : (4*u^3/3)*S = α*(u*θ)^3/3 := by
      rw [mul_pow, mul_left_comm α, hC]
      ring
    have hC'' : -(4*u^3/3)*S = -(α*(u*θ)^3/3) := by
      calc
        _ = -((4*u^3/3)*S) := by ring
        _ = _ := congrArg Neg.neg hC'
    rw [hC'']
    unfold logOneAddQuarticDefect
    ring
  have hGauss := log_poissonSwitchBridgeEnergyMomentMatchedLaplace_sub_log_laplace hu N
  have hS := (summable_poissonSwitchBridgeSineVariance_pow_tail (q := 3) (by decide) N).mul_left (4*u^3/3)
  have hD := summable_poissonSwitchBridgeEnergyLaplaceCubicDefect_tail hu N
  have he : (∑' k : ℕ, poissonSwitchBridgeEnergyModeQuarticDefect u (N+k)) =
      (4*u^3/3)*S-(∑' k : ℕ, poissonSwitchBridgeEnergyLaplaceCubicDefect u (N+k)) := by
    simp only [poissonSwitchBridgeEnergyModeQuarticDefect, hS.tsum_sub hD, tsum_mul_left]
    rfl
  rw [he]
  linarith

theorem tendsto_seventh_power_mul_switchBridgeEnergy_modeQuarticDefect_tail {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun N : ℕ ↦ (N:ℝ)^7 *
      ∑' k : ℕ, poissonSwitchBridgeEnergyModeQuarticDefect u (N+k)) atTop
      (𝓝 (2*(u*(poissonSwitchVarianceRate/Real.pi^2))^4/7)) := by
  have h := tendsto_scaled_summation_tail_of_sineVariance_power_bounds
    (q := 4) (by decide) (A := 2*u^4) (b := 2*u) (by positivity) (by positivity)
    (poissonSwitchBridgeEnergyModeQuarticDefect_bounds hu)
  norm_num only [Nat.reduceMul,Nat.reduceSub,Nat.cast_ofNat] at h
  have he : (2*u^4)*(poissonSwitchVarianceRate/Real.pi^2)^4/7 =
      2*(u*(poissonSwitchVarianceRate/Real.pi^2))^4/7 := by ring
  exact he ▸ h

end NHBandPoisson.PlanarPoissonSample
