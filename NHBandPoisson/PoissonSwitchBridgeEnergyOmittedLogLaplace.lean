module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyTwoGammaLaw

/-! The retained modes factor out of the two energy transforms.
The true omitted log transform is a convergent sum of logarithms. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyOmittedLogLaplace (u : ℝ) (N : ℕ) : ℝ :=
  -(∑' k : ℕ, Real.log (1+2*u*poissonSwitchBridgeSineVariance (N+k)))/2

def poissonSwitchBridgeEnergyTwoGammaOmittedLogLaplace (u : ℝ) (N : ℕ) : ℝ :=
  let α := poissonSwitchBridgeEnergyTwoGammaShape N
  let θ := poissonSwitchBridgeEnergyTwoGammaScale N
  (-u)*poissonSwitchBridgeEnergyTwoGammaShift N -
    α false*Real.log (1+u*θ false)-α true*Real.log (1+u*θ true)

theorem summable_poissonSwitchBridgeEnergy_omitted_logTerms {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    Summable (fun k : ℕ ↦ Real.log (1+2*u*poissonSwitchBridgeSineVariance (N+k))) := by
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  have hx (k : ℕ) : 0 < x k := poissonSwitchBridgeSineVariance_pos _
  have hX : Summable x := by
    simpa only [pow_one] using summable_poissonSwitchBridgeSineVariance_pow_tail (q:=1) (by decide) N
  refine (hX.mul_left (2*u)).of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
  · exact Real.log_nonneg (le_add_of_nonneg_right (by positivity [hx k]))
  · have h := Real.log_le_sub_one_of_pos (show 0 < 1+2*u*x k by positivity [hx k])
    exact h.trans_eq (by ring)

theorem log_poissonSwitchBridgeEnergyLaplace_eq_partial_add_omitted {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    Real.log (poissonSwitchBridgeEnergyLaplace u) =
      Real.log (poissonSwitchBridgeEnergyPartialLaplace u N)+poissonSwitchBridgeEnergyOmittedLogLaplace u N := by
  let x (k : ℕ) := poissonSwitchBridgeSineVariance (N+k)
  let G (k : ℕ) := Real.log (1+2*u*x k)
  have hX : Summable x := by
    simpa only [pow_one] using summable_poissonSwitchBridgeSineVariance_pow_tail (q:=1) (by decide) N
  have hG : Summable G := summable_poissonSwitchBridgeEnergy_omitted_logTerms hu N
  have h : (∑' k : ℕ, poissonSwitchBridgeEnergyLaplaceLogDefect u (N+k)) =
      u*poissonSwitchBridgeEnergyOmittedMean N+poissonSwitchBridgeEnergyOmittedLogLaplace u N := by
    change (∑' k : ℕ, (u*x k-G k/2)) =
      u*poissonSwitchBridgeEnergyOmittedMean N+(-(∑' k : ℕ, G k))/2
    rw [(hX.mul_left u).tsum_sub (hG.div_const 2),tsum_mul_left,tsum_div_const,
      poissonSwitchBridgeEnergyOmittedMean_eq_tsum]
    change u*(∑' k : ℕ, x k)-(∑' k : ℕ, G k)/2 =
      u*(∑' k : ℕ, x k)+(-(∑' k : ℕ, G k))/2
    ring
  have hL := log_poissonSwitchBridgeEnergyLaplace_sub_log_meanCorrectedLaplace hu N
  rw [h,poissonSwitchBridgeEnergyMeanCorrectedLaplace,
    Real.log_mul (Real.exp_pos _).ne' (poissonSwitchBridgeEnergyPartialLaplace_pos hu N).ne',Real.log_exp] at hL
  linarith

theorem log_poissonSwitchBridgeEnergyTwoGammaLaplace_eq_partial_add_omitted {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    Real.log (poissonSwitchBridgeEnergyTwoGammaLaplace u N) =
      Real.log (poissonSwitchBridgeEnergyPartialLaplace u N)+poissonSwitchBridgeEnergyTwoGammaOmittedLogLaplace u N := by
  unfold poissonSwitchBridgeEnergyTwoGammaLaplace poissonSwitchBridgeEnergyTwoGammaOmittedLogLaplace
  rw [Real.log_mul (poissonSwitchBridgeEnergyPartialLaplace_pos hu N).ne' (Real.exp_pos _).ne',Real.log_exp]

end NHBandPoisson.PlanarPoissonSample
