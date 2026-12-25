module

public import NHBandPoisson.PoissonSwitchBridgeEnergyPositiveBiasLaw
public import NHBandPoisson.PoissonSwitchBridgeEnergyUniformInterpolation
public import NHBandPoisson.PoissonSwitchBridgeEnergyTwoGammaLogResolvent
public import NHBandPoisson.RealExpDividedDifference

/-! The exact two-gamma Laplace bias factors into the quadrature
defect, the sixth power of the transform argument, and a probability
transform. The added nonnegative energy has mean tending to zero. -/

public noncomputable section

open Filter MeasureTheory
open scoped Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

set_option maxHeartbeats 2800000 in
theorem log_twoGammaLaplace_bias_eq_positiveBiasLaplace (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.log (poissonSwitchBridgeEnergyLaplace u)-Real.log (poissonSwitchBridgeEnergyTwoGammaLaplace u N) =
      (32/6 : ℝ)*poissonSwitchBridgeEnergyQuadratureSixthDefect N*u^6*
        (∫ y, Real.exp (-u*y) ∂(poissonSwitchBridgeEnergyPositiveBiasLaw N : Measure ℝ)) := by
  let F (t : ℝ) := 2*t*poissonSwitchBridgeEnergyQuadratureResolventDefect N (2*t)
  obtain ⟨_,h⟩ := intervalIntegrable_and_integral_twoGamma_log_bias hu N
  change (∫ t in 0..u, F t) = _ at h
  have hScale := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) F u
  rw [smul_eq_mul,mul_zero,mul_one] at hScale
  rw [← h,← hScale,integral_exp_neg_mul_poissonSwitchBridgeEnergyPositiveBiasLaw N hu]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro s hs
  have hA : 0 ≤ 2*u*s := by positivity [hs.1]
  have hD := poissonSwitchBridgeEnergyQuadratureResolventDenominator_pos N hA
  have hE := poissonSwitchBridgeEnergyQuadratureSixthDefect_pos N
  have he : 2*(u*s) = 2*u*s := by ring
  dsimp only [F]
  rw [he,poissonSwitchBridgeEnergyQuadratureResolventDefect_eq N hA]
  field_simp [hE.ne',hD.ne'] <;> ring

def poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  independentRealSumWithShiftLaw 0 (poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw N)
    (poissonSwitchBridgeEnergyPositiveBiasLaw N)

theorem ae_poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw_nonneg (N : ℕ) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw N : Measure ℝ), 0 ≤ x :=
  ae_independentRealSumWithShiftLaw_nonneg le_rfl
    (ae_poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw_nonneg N)
    (ae_poissonSwitchBridgeEnergyPositiveBiasLaw_nonneg N)

theorem integrable_id_and_mean_poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw_le (N : ℕ) :
    let R := (poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw N : Measure ℝ)
    Integrable id R ∧ (∫ x, x ∂R) ≤ poissonSwitchBridgeEnergyOmittedMean N+
      2*(poissonSwitchBridgeSineVariance N+2*poissonSwitchBridgeEnergyQuadratureNode N false+
        2*poissonSwitchBridgeEnergyQuadratureNode N true) := by
  obtain ⟨hI,hM⟩ := integrable_id_and_mean_poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw N
  obtain ⟨hJ,hB⟩ := integrable_id_and_mean_poissonSwitchBridgeEnergyPositiveBiasLaw_le N
  obtain ⟨hK,hS⟩ := integrable_id_and_mean_independentRealSumWithShiftLaw 0 hI hJ
  exact ⟨hK,by rw [poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw,hS,zero_add,hM]; exact add_le_add_right hB _⟩

theorem tendsto_mean_poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw :
    Tendsto (fun N ↦ ∫ x, x ∂(poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw N : Measure ℝ))
      atTop (𝓝 0) := by
  have h := tendsto_poissonSwitchBridgeEnergyOmittedMean.add
    (((tendsto_poissonSwitchBridgeSineVariance.add
      ((tendsto_poissonSwitchBridgeEnergyQuadratureNode false).const_mul 2)).add
      ((tendsto_poissonSwitchBridgeEnergyQuadratureNode true).const_mul 2)).const_mul 2)
  simp only [mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun N ↦ integral_nonneg_of_ae (ae_poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw_nonneg N))
    (fun N ↦ (integrable_id_and_mean_poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw_le N).2)

set_option maxHeartbeats 2800000 in
theorem twoGammaLaplace_bias_eq_comparisonRemainderLaplace (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    poissonSwitchBridgeEnergyLaplace u-poissonSwitchBridgeEnergyTwoGammaLaplace u N =
      (32/6 : ℝ)*poissonSwitchBridgeEnergyQuadratureSixthDefect N*u^6*
        (poissonSwitchBridgeEnergyPartialLaplace u N*
          (∫ x, Real.exp (-u*x) ∂(poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw N : Measure ℝ))) := by
  let L := poissonSwitchBridgeEnergyPartialLaplace u N
  let a := poissonSwitchBridgeEnergyOmittedLogLaplace u N
  let b := poissonSwitchBridgeEnergyTwoGammaOmittedLogLaplace u N
  have hL : 0 < L := poissonSwitchBridgeEnergyPartialLaplace_pos hu N
  have hT : poissonSwitchBridgeEnergyLaplace u = L*Real.exp a := by
    have h := congrArg Real.exp (log_poissonSwitchBridgeEnergyLaplace_eq_partial_add_omitted hu N)
    rw [Real.exp_log (poissonSwitchBridgeEnergyLaplace_pos hu),Real.exp_add,Real.exp_log hL] at h
    exact h
  have hQ : poissonSwitchBridgeEnergyTwoGammaLaplace u N = L*Real.exp b := rfl
  have hB : a-b = (32/6 : ℝ)*poissonSwitchBridgeEnergyQuadratureSixthDefect N*u^6*
        (∫ y, Real.exp (-u*y) ∂(poissonSwitchBridgeEnergyPositiveBiasLaw N : Measure ℝ)) := by
    rw [← log_twoGammaLaplace_bias_eq_positiveBiasLaplace N hu,
      log_poissonSwitchBridgeEnergyLaplace_eq_partial_add_omitted hu N,
      log_poissonSwitchBridgeEnergyTwoGammaLaplace_eq_partial_add_omitted hu N]
    unfold a b
    ring
  rw [hT,hQ,← mul_sub,exp_sub_exp_eq_sub_mul_integral,hB,
    poissonSwitchBridgeEnergyTwoGammaComparisonRemainderLaw,integral_exp_neg_mul_independentRealSumWithShiftLaw,
    mul_zero,Real.exp_zero,one_mul,integral_exp_neg_mul_poissonSwitchBridgeEnergyUniformInterpolatedOmittedLaw N hu]
  unfold a b L
  ring

end NHBandPoisson.PlanarPoissonSample
