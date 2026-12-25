module

public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadraturePositiveBias
public import NHBandPoisson.PoissonSwitchBridgeEnergyGammaQuadratureUniformInterpolation
public import NHBandPoisson.RealExpDividedDifference

/-! The exact Laplace bias factors through the retained modes convolved
with a nonnegative law whose mean tends to zero. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient (d : ℕ) : ℝ :=
  (2:ℝ)^(2*d+1)/((2*d+2:ℕ):ℝ)

set_option maxHeartbeats 4500000 in
theorem log_gammaQuadratureLaplace_bias_eq_positiveBiasLaplace (N : ℕ) {d : ℕ}
    (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    Real.log (poissonSwitchBridgeEnergyLaplace u)-
      Real.log (poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd) =
        poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
          poissonSwitchBridgeEnergyGammaQuadratureDefect N hd*u^(2*d+2)*
          (∫ y, Real.exp (-u*y) ∂(poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw N hd : Measure ℝ)) := by
  let F (t : ℝ) := 2*t*poissonSwitchBridgeEnergyGammaQuadratureResolventDefect N hd (2*t)
  let Q := poissonSwitchBridgeEnergyGammaQuadrature N hd
  let x := poissonSwitchBridgeTailSineVariance N
  let E := poissonSwitchBridgeEnergyGammaQuadratureDefect N hd
  let R (s : ℝ) := ∏ t ∈ Q.nodes, (1+(2*u*s)*t)
  let G (s : ℝ) := ∑' k : ℕ, (x k)^2*(Q.nodal.eval (x k))^2/(1+(2*u*s)*x k)
  let p := 2*d+1
  obtain ⟨_,h⟩ := intervalIntegrable_and_integral_gammaQuadrature_log_bias N hd hu
  change (∫ t in 0..u, F t) = _ at h
  have hScale := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=1) F u
  rw [smul_eq_mul,mul_zero,mul_one] at hScale
  rw [← h,← hScale,integral_exp_neg_mul_poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw N hd hu]
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [Set.uIcc_of_le zero_le_one]
  intro s hs
  have hA : 0 ≤ 2*u*s := by positivity [hs.1]
  have hR : 0 < R s := by
    unfold R
    apply Finset.prod_pos
    intro t ht
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hA (Q.nodes_mem t ht).1.le)
  have hE : 0 < E := poissonSwitchBridgeEnergyGammaQuadratureDefect_pos N hd
  have he : 2*(u*s) = 2*u*s := by ring
  dsimp only [F]
  rw [he,poissonSwitchBridgeEnergyGammaQuadratureResolventDefect_eq N hd hA]
  change u*((2*u*s)*((2*u*s)^(2*d)/(R s)^2*G s)) =
    ((2:ℝ)^p/((p+1:ℕ):ℝ)*E*u^(p+1))*(((p:ℝ)+1)*s^p*(G s/(E*(R s)^2)))
  rw [Nat.cast_add,Nat.cast_one]
  have h0 : (p:ℝ)+1 ≠ 0 := by positivity
  calc
    _ = u*(2*u*s)^p*G s/(R s)^2 := by
      unfold p
      rw [pow_succ' (2*u*s) (2*d)]
      ring
    _ = _ := by
      rw [mul_pow,mul_pow,pow_succ u p]
      field_simp [h0,hE.ne',hR.ne'] <;> ring

def poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw (N : ℕ) {d : ℕ}
    (hd : 0 < d) : ProbabilityMeasure ℝ :=
  independentRealSumWithShiftLaw 0
    (poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw N hd)
    (poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw N hd)

theorem ae_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_nonneg (N : ℕ) {d : ℕ}
    (hd : 0 < d) :
    ∀ᵐ x ∂(poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd : Measure ℝ), 0 ≤ x :=
  ae_independentRealSumWithShiftLaw_nonneg le_rfl
    (ae_poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw_nonneg N hd)
    (ae_poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw_nonneg N hd)

theorem integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_le
    (N : ℕ) {d : ℕ} (hd : 0 < d) :
    let R := (poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd : Measure ℝ)
    Integrable id R ∧ (∫ x, x ∂R) ≤ poissonSwitchBridgeEnergyOmittedMean N+
      2*(1+4*(d:ℝ))*poissonSwitchBridgeSineVariance N := by
  obtain ⟨hI,hM⟩ := integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw N hd
  obtain ⟨hJ,hB⟩ := integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw_le N hd
  obtain ⟨hK,hS⟩ := integrable_id_and_mean_independentRealSumWithShiftLaw 0 hI hJ
  exact ⟨hK,by
    rw [poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw,hS,zero_add,hM]
    exact add_le_add_right hB _⟩

theorem tendsto_mean_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw
    {d : ℕ} (hd : 0 < d) :
    Tendsto (fun N ↦ ∫ x, x ∂(poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd : Measure ℝ))
      atTop (𝓝 0) := by
  have h := tendsto_poissonSwitchBridgeEnergyOmittedMean.add
    (tendsto_poissonSwitchBridgeSineVariance.const_mul (2*(1+4*(d:ℝ))))
  simp only [mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun N ↦ integral_nonneg_of_ae (ae_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_nonneg N hd))
    (fun N ↦ (integrable_id_and_mean_poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw_le N hd).2)

set_option maxHeartbeats 3900000 in
theorem gammaQuadratureLaplace_bias_eq_comparisonRemainderLaplace (N : ℕ) {d : ℕ}
    (hd : 0 < d) {u : ℝ} (hu : 0 ≤ u) :
    poissonSwitchBridgeEnergyLaplace u-poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd =
      poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
        poissonSwitchBridgeEnergyGammaQuadratureDefect N hd*u^(2*d+2)*
        (poissonSwitchBridgeEnergyPartialLaplace u N*
          (∫ x, Real.exp (-u*x) ∂(poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw N hd : Measure ℝ))) := by
  let L := poissonSwitchBridgeEnergyPartialLaplace u N
  let a := poissonSwitchBridgeEnergyOmittedLogLaplace u N
  let b := poissonSwitchBridgeEnergyGammaQuadratureOmittedLogLaplace u N hd
  have hL : 0 < L := poissonSwitchBridgeEnergyPartialLaplace_pos hu N
  have hT : poissonSwitchBridgeEnergyLaplace u = L*Real.exp a := by
    have h := congrArg Real.exp (log_poissonSwitchBridgeEnergyLaplace_eq_partial_add_omitted hu N)
    rw [Real.exp_log (poissonSwitchBridgeEnergyLaplace_pos hu),Real.exp_add,Real.exp_log hL] at h
    exact h
  have hQ : poissonSwitchBridgeEnergyGammaQuadratureLaplace u N hd = L*Real.exp b := rfl
  have hLog (t : ℝ) : Real.log (L*Real.exp t) = Real.log L+t := by
    rw [Real.log_mul hL.ne' (Real.exp_pos _).ne',Real.log_exp]
  have hB : a-b = poissonSwitchBridgeEnergyGammaQuadratureBiasCoefficient d*
        poissonSwitchBridgeEnergyGammaQuadratureDefect N hd*u^(2*d+2)*
        (∫ y, Real.exp (-u*y) ∂(poissonSwitchBridgeEnergyGammaQuadraturePositiveBiasLaw N hd : Measure ℝ)) := by
    rw [← log_gammaQuadratureLaplace_bias_eq_positiveBiasLaplace N hd hu,hT,hQ,hLog,hLog]
    ring
  rw [hT,hQ,← mul_sub,exp_sub_exp_eq_sub_mul_integral,hB,
    poissonSwitchBridgeEnergyGammaQuadratureComparisonRemainderLaw,
    integral_exp_neg_mul_independentRealSumWithShiftLaw,mul_zero,Real.exp_zero,one_mul,
    integral_exp_neg_mul_poissonSwitchBridgeEnergyGammaQuadratureUniformInterpolatedLaw N hd hu]
  unfold a b L
  ring

end NHBandPoisson.PlanarPoissonSample
