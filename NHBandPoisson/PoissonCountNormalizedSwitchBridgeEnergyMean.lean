module

public import NHBandPoisson.PoissonSwitchBridgeEnergyMean
public import NHBandPoisson.SwitchProfileEnergyLimit

/-! The mean of the limiting observed-count energy includes the
inverse of the mean switch rate. -/

@[expose] public noncomputable section

open MeasureTheory

namespace NHBandPoisson

theorem unitIntervalPathEnergy_smul (c : ℝ) (f : C(unitInterval, ℝ)) :
    unitIntervalPathEnergy (c • f) = c^2*unitIntervalPathEnergy f := by
  simp only [unitIntervalPathEnergy,ContinuousMap.smul_apply,smul_eq_mul,mul_pow,integral_const_mul]

namespace PlanarPoissonSample

set_option maxHeartbeats 7500000 in
theorem integrable_id_and_integral_poissonCountNormalizedSwitchBridgeEnergyLimitLaw :
    let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw : Measure ℝ)
    Integrable id Q ∧ (∫ x, x ∂Q) = poissonSwitchVarianceRate/(6*(4/Real.pi)) := by
  intro Q
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := (Real.sqrt (4/Real.pi))⁻¹
  let S (f : C(unitInterval, ℝ)) := c • f
  have hS : Continuous S := continuous_id.const_smul c
  have hE : Measurable unitIntervalPathEnergy := continuous_unitIntervalPathEnergy.measurable
  have hQ : Q = μ.map (unitIntervalPathEnergy ∘ S) := by
    change (μ.map S).map unitIntervalPathEnergy = _
    rw [Measure.map_map hE hS.measurable]
  have hC : c^2 = (4/Real.pi)⁻¹ := by
    unfold c
    rw [inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 4/Real.pi)]
  obtain ⟨hI,hMean⟩ := integrable_unitIntervalPathEnergy_and_integral_poissonSwitchBrownianBridgePathLaw
  rw [hQ]
  have hMeas : Measurable (unitIntervalPathEnergy ∘ S) := hE.comp hS.measurable
  refine ⟨(integrable_map_measure measurable_id.aestronglyMeasurable hMeas.aemeasurable).mpr ?_,?_⟩
  · change Integrable (fun f ↦ unitIntervalPathEnergy (c • f)) μ
    simp_rw [unitIntervalPathEnergy_smul]
    exact hI.const_mul _
  · change (∫ x, id x ∂μ.map (unitIntervalPathEnergy ∘ S)) = _
    rw [integral_map hMeas.aemeasurable measurable_id.aestronglyMeasurable]
    change (∫ f, unitIntervalPathEnergy (c • f) ∂μ) = _
    simp_rw [unitIntervalPathEnergy_smul]
    rw [integral_const_mul]
    change (∫ f, unitIntervalPathEnergy f ∂μ) = poissonSwitchVarianceRate/6 at hMean
    rw [hMean,hC,div_mul_eq_div_div]
    ring

end PlanarPoissonSample

end NHBandPoisson
