module

public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeRangeTailBound

/-! The first two moments of the count-normalized raw Poisson range
converge to the corresponding moments of the rescaled bridge range. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem integral_id_poissonCountNormalizedSwitchBridgeRangeLimitLaw :
    (∫ x, x ∂(poissonCountNormalizedSwitchBridgeRangeLimitLaw : Measure ℝ)) =
      (Real.sqrt (4/Real.pi))⁻¹*Real.sqrt (Real.pi*poissonSwitchVarianceRate/2) := by
  rw [poissonCountNormalizedSwitchBridgeRangeLimitLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]
  let c := (Real.sqrt (4/Real.pi))⁻¹
  have hC : Measurable (fun x : ℝ ↦ c*x) := measurable_id.const_mul c
  have h := integral_map (μ:=(poissonSwitchBrownianBridgeRangeLaw : Measure ℝ))
    hC.aemeasurable measurable_id.aestronglyMeasurable
  simp only [id_eq] at h
  rw [h,integral_const_mul,integral_id_poissonSwitchBrownianBridgeRangeLaw]

theorem integral_sq_poissonCountNormalizedSwitchBridgeRangeLimitLaw :
    (∫ x, x^2 ∂(poissonCountNormalizedSwitchBridgeRangeLimitLaw : Measure ℝ)) =
      (4/Real.pi)⁻¹*(poissonSwitchVarianceRate*Real.pi^2/6) := by
  rw [poissonCountNormalizedSwitchBridgeRangeLimitLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]
  let c := (Real.sqrt (4/Real.pi))⁻¹
  have hC : Measurable (fun x : ℝ ↦ c*x) := measurable_id.const_mul c
  let Q := (poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)
  change (∫ x, x^2 ∂Q.map (fun x ↦ c*x)) = _
  have hX : AEStronglyMeasurable (fun x : ℝ ↦ x^2) (Q.map (fun x ↦ c*x)) :=
    (continuous_id.pow 2).measurable.aestronglyMeasurable
  rw [integral_map hC.aemeasurable hX]
  change (∫ x, (c*x)^2 ∂(poissonSwitchBrownianBridgeRangeLaw : Measure ℝ)) = _
  simp_rw [mul_pow,integral_const_mul,integral_sq_poissonSwitchBrownianBridgeRangeLaw]
  unfold c
  rw [inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 4/Real.pi)]

theorem ae_poissonCountNormalizedSwitchBridgeRangeLimitLaw_nonneg :
    ∀ᵐ x ∂(poissonCountNormalizedSwitchBridgeRangeLimitLaw : Measure ℝ), 0 ≤ x := by
  rw [poissonCountNormalizedSwitchBridgeRangeLimitLaw_eq_scaled,ProbabilityMeasure.toMeasure_map]
  let c := (Real.sqrt (4/Real.pi))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hC : Measurable (fun x : ℝ ↦ c*x) := measurable_id.const_mul c
  exact (ae_map_iff hC.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
    (ae_poissonSwitchBrownianBridgeRangeLaw_pos.mono fun _ h ↦ mul_nonneg hc h.le)

theorem tendsto_poissonCountNormalizedRawSwitchBridgeRange_first_two_moments :
    Tendsto (fun n ↦ ∫ p, poissonCountNormalizedRawSwitchBridgeRange n p ∂law) atTop
      (𝓝 ((Real.sqrt (4/Real.pi))⁻¹*Real.sqrt (Real.pi*poissonSwitchVarianceRate/2))) ∧
    Tendsto (fun n ↦ ∫ p, (poissonCountNormalizedRawSwitchBridgeRange n p)^2 ∂law) atTop
      (𝓝 ((4/Real.pi)⁻¹*(poissonSwitchVarianceRate*Real.pi^2/6))) := by
  obtain ⟨K,hK,hBound⟩ := exists_measureReal_poissonCountNormalizedRawSwitchBridgeRange_gt_le
  let Q := (poissonCountNormalizedSwitchBridgeRangeLimitLaw : Measure ℝ)
  have h :=
    tendsto_integral_and_sq_of_tendsto_nonnegative_tails_of_invFourth law Q
      (Y:=poissonCountNormalizedRawSwitchBridgeRange) (X:=id)
      (fun n ↦ (measurable_poissonCountNormalizedRawSwitchBridgeRange n).aemeasurable) measurable_id.aemeasurable
      (fun n ↦ ae_of_all _ (poissonCountNormalizedRawSwitchBridgeRange_nonneg n))
      ae_poissonCountNormalizedSwitchBridgeRangeLimitLaw_nonneg hK hBound
      (fun t _ ↦ by
        rw [show Q.real {x : ℝ | t < id x} = poissonCountNormalizedSwitchBridgeKuiperTail t from
          measureReal_poissonCountNormalizedSwitchBridgeRangeLimitLaw_Ioi t]
        exact tendsto_measureReal_poissonCountNormalizedRawSwitchBridgeRange_gt t)
  simpa only [Q,id_eq,integral_id_poissonCountNormalizedSwitchBridgeRangeLimitLaw,
    integral_sq_poissonCountNormalizedSwitchBridgeRangeLimitLaw] using h

end NHBandPoisson.PlanarPoissonSample
