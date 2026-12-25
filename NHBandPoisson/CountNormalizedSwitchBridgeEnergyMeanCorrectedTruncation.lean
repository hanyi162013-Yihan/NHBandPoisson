module

public import NHBandPoisson.CountNormalizedSwitchBridgeEnergyLinearTruncation
public import NHBandPoisson.PoissonSwitchBridgeEnergyRemainderVariance
public import NHBandPoisson.IndependentShiftTailError

/-! Adding the omitted mean to the finite Gaussian sum improves its
threshold-uniform error bound to order N to the power minus three halves. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchBridgeEnergyOmittedMean (N : ℕ) : ℝ :=
  poissonSwitchVarianceRate / 6 - ∑ k ∈ Finset.range N, poissonSwitchBridgeSineVariance k

theorem integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean (N : ℕ) :
    (∫ f, unitIntervalPathEnergy f - poissonSwitchBridgeEnergyPartialSum N f
        ∂(poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))) =
      poissonSwitchBridgeEnergyOmittedMean N := by
  have hE := integrable_unitIntervalPathEnergy_and_integral_poissonSwitchBrownianBridgePathLaw
  have hP := integrable_and_integral_poissonSwitchBridgeEnergyPartialSum N
  rw [integral_sub hE.1 hP.1, hE.2, hP.2, poissonSwitchBridgeEnergyOmittedMean]

def poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw (N : ℕ) :
    ProbabilityMeasure ℝ :=
  (poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw N).map
    (fun x ↦ x + (4/Real.pi)⁻¹ * poissonSwitchBridgeEnergyOmittedMean N)

theorem poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw_eq_finite_gaussian_sum
    (N : ℕ) :
    (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ) =
      (Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)).map
        (fun x ↦ (∑ i : Fin N, ((4/Real.pi)⁻¹ * poissonSwitchBridgeSineVariance i.val)*(x i)^2) +
          (4/Real.pi)⁻¹ * poissonSwitchBridgeEnergyOmittedMean N) := by
  let F (x : Fin N → ℝ) : ℝ :=
    ∑ i : Fin N, ((4/Real.pi)⁻¹ * poissonSwitchBridgeSineVariance i.val)*(x i)^2
  let m := (4/Real.pi)⁻¹ * poissonSwitchBridgeEnergyOmittedMean N
  have hF : Measurable F := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_pi_apply i : Measurable (fun x : Fin N → ℝ ↦ x i)).pow_const 2).const_mul _
  change ((poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw N : Measure ℝ).map
    (fun x ↦ x+m)) = _
  rw [poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw_eq_finite_gaussian_sum]
  exact Measure.map_map (measurable_id.add_const m) hF

theorem countNormalizedSwitchBridgeEnergyMeanCorrected_tailDifference_eq_unscaled
    (N : ℕ) (x : ℝ) :
    let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
    let QN := (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ)
    let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
    let c := (4/Real.pi)⁻¹
    Q.real (Ioi x) - QN.real (Ioi x) =
      (μ.map unitIntervalPathEnergy).real (Ioi (x/c)) -
        (μ.map (poissonSwitchBridgeEnergyPartialSum N)).real
          (Ioi (x/c-poissonSwitchBridgeEnergyOmittedMean N)) := by
  intro Q QN μ c
  let E := unitIntervalPathEnergy
  let X := poissonSwitchBridgeEnergyPartialSum N
  let m := poissonSwitchBridgeEnergyOmittedMean N
  have hc : 0 < c := by unfold c; positivity
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hE : Measurable E := continuous_unitIntervalPathEnergy.measurable
  have hQ : Q.real (Ioi x) = (μ.map E).real (Ioi (x/c)) := by
    have hMap : Q = μ.map (fun f ↦ c*E f) := congrArg ProbabilityMeasure.toMeasure
      poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
    rw [hMap, measureReal_def, measureReal_def, Measure.map_apply (hE.const_mul c) measurableSet_Ioi,
      Measure.map_apply hE measurableSet_Ioi]
    congr 2
    ext f
    change x < c*E f ↔ x/c < E f
    rw [div_lt_iff₀ hc, mul_comm (E f)]
  have hQN : QN.real (Ioi x) = (μ.map X).real (Ioi (x/c-m)) := by
    have hMap : QN = μ.map (fun f ↦ c*X f + c*m) :=
      Measure.map_map (measurable_id.add_const (c*m)) (hX.const_mul c)
    rw [hMap, measureReal_def, measureReal_def,
      Measure.map_apply ((hX.const_mul c).add_const (c*m)) measurableSet_Ioi,
      Measure.map_apply hX measurableSet_Ioi]
    congr 2
    ext f
    change x < c*X f+c*m ↔ x/c-m < X f
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hc, mul_comm _ c, mul_add]
  rw [hQ, hQN]

set_option maxHeartbeats 1000000 in
theorem abs_measureReal_poissonCountNormalizedSwitchBridgeEnergy_meanCorrected_truncation_le
    {N : ℕ} (hN : 2 ≤ N) (x : ℝ) :
    let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
    let QN := (poissonCountNormalizedSwitchBridgeEnergyMeanCorrectedTruncatedLaw N : Measure ℝ)
    |Q.real (Ioi x) - QN.real (Ioi x)| ≤ Real.sqrt (2 / (3 * (N : ℝ)^3)) := by
  intro Q QN
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let E := unitIntervalPathEnergy
  let X := poissonSwitchBridgeEnergyPartialSum N
  let Y (f : C(unitInterval, ℝ)) := E f-X f
  let c := (4/Real.pi)⁻¹
  let a := poissonSwitchVarianceRate / Real.pi^2
  let m := poissonSwitchBridgeEnergyOmittedMean N
  have ha : 0 < a := div_pos poissonSwitchVarianceRate_pos (sq_pos_of_pos Real.pi_pos)
  have hX : Measurable X := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable
  have hE : Measurable E := continuous_unitIntervalPathEnergy.measurable
  have hY : Measurable Y := hE.sub hX
  have hV := memLp_two_and_variance_poissonSwitchBridgeEnergy_remainder_le
    (show 0 < N by omega)
  change MemLp Y 2 μ ∧ variance Y μ ≤ 2*a^2/(3*(N:ℝ)^3) at hV
  have hI : Integrable Y μ := hV.1.integrable (by simp)
  have hInd : IndepFun X Y μ := indepFun_poissonSwitchBridgeEnergyPartialSum_remainder N
  have he : (fun f ↦ X f+Y f) = E := by
    funext f
    dsimp [Y]
    ring
  have hMean : (∫ f, Y f ∂μ) = m :=
    integral_poissonSwitchBridgeEnergy_remainder_eq_omittedMean N
  have hBound := abs_measureReal_exceedance_sub_shift_le_of_indepFun hX hY hInd
    poissonSwitchBridgeEnergyDensityBound_pos.le hI
    (fun t _ h ↦ measure_poissonSwitchBridgeEnergyPartialSum_Ioc_le hN t h) (x/c) m
  rw [he] at hBound
  rw [countNormalizedSwitchBridgeEnergyMeanCorrected_tailDifference_eq_unscaled]
  calc
    _ ≤ poissonSwitchBridgeEnergyDensityBound * (∫ f, |Y f-m| ∂μ) := hBound
    _ ≤ poissonSwitchBridgeEnergyDensityBound * Real.sqrt (variance Y μ) :=
      mul_le_mul_of_nonneg_left (by rw [← hMean]; exact integral_abs_sub_mean_le_sqrt_variance hV.1)
        poissonSwitchBridgeEnergyDensityBound_pos.le
    _ ≤ poissonSwitchBridgeEnergyDensityBound * Real.sqrt (2*a^2/(3*(N:ℝ)^3)) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV.2) poissonSwitchBridgeEnergyDensityBound_pos.le
    _ = _ := by
      have hCoeff : poissonSwitchBridgeEnergyDensityBound * a = 1 := by
        rw [poissonSwitchBridgeEnergyDensityBound_eq]
        unfold a
        field_simp [Real.pi_ne_zero, poissonSwitchVarianceRate_pos.ne']
      rw [show 2*a^2/(3*(N:ℝ)^3) = a^2*(2/(3*(N:ℝ)^3)) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le, ← mul_assoc, hCoeff, one_mul]

end NHBandPoisson.PlanarPoissonSample
