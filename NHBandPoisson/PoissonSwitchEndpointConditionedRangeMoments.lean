module

public import NHBandPoisson.PoissonSwitchEndpointConditionedEnergyMean
public import NHBandPoisson.PoissonCountNormalizedSwitchBridgeRangeMoments
public import NHBandPoisson.SwitchEndpointConditionedExtremeReadouts

/-! The first two Kuiper moments persist under fixed upper
count-threshold conditioning in the Poisson model. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

theorem integrable_id_and_sq_poissonCountNormalizedSwitchBridgeRangeLimitLaw :
    let μ := (poissonCountNormalizedSwitchBridgeRangeLimitLaw:Measure ℝ)
    Integrable id μ ∧ Integrable (fun x : ℝ ↦ x^2) μ := by
  intro μ
  let ν := (poissonSwitchBrownianBridgeRangeLaw:Measure ℝ)
  let c := (Real.sqrt (4/Real.pi))⁻¹
  let T (x : ℝ) := c*x
  have hT : Measurable T := measurable_id.const_mul c
  have hSq : Measurable (fun x : ℝ ↦ x^2) := measurable_id.pow_const 2
  have hMap : μ = ν.map T := congrArg ProbabilityMeasure.toMeasure
    poissonCountNormalizedSwitchBridgeRangeLimitLaw_eq_scaled
  rw [hMap,integrable_map_measure measurable_id.aestronglyMeasurable hT.aemeasurable,
    integrable_map_measure hSq.aestronglyMeasurable hT.aemeasurable]
  constructor
  · exact integrable_id_poissonSwitchBrownianBridgeRangeLaw.const_mul c
  · change Integrable (fun x : ℝ ↦ (c*x)^2) ν
    simp_rw [mul_pow]
    exact integrable_sq_poissonSwitchBrownianBridgeRangeLaw.const_mul (c^2)

set_option maxHeartbeats 2000000 in
theorem tendsto_conditioned_poissonSwitchRange_first_two_moments (a : ℝ) :
    let E (n : ℕ) := {p : State | a < poissonSwitchEndpointFluctuation n p}
    let P (n : ℕ) := conditionedObservationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeRange n) (E n)
    Tendsto (fun n ↦ ∫ x, x ∂(P n:Measure ℝ)) atTop
      (𝓝 ((Real.sqrt (4/Real.pi))⁻¹*Real.sqrt (Real.pi*poissonSwitchVarianceRate/2))) ∧
    Tendsto (fun n ↦ ∫ x, x^2 ∂(P n:Measure ℝ)) atTop
      (𝓝 ((4/Real.pi)⁻¹*(poissonSwitchVarianceRate*Real.pi^2/6))) := by
  intro E P
  let F := poissonCountNormalizedRawSwitchBridgeRange
  let Q := poissonCountNormalizedSwitchBridgeRangeLimitLaw
  let q := (poissonSwitchGaussianLimitLaw:Measure ℝ).real (Ioi a)/2
  have hq : 0 < q := half_pos (measureReal_poissonSwitchGaussianLimitLaw_Ioi_pos a)
  have hMass : ∀ᶠ n in atTop, q ≤ law.real (E n) :=
    ((tendsto_order.mp (tendsto_measureReal_poissonSwitchEndpoint_gt a)).1 q
      (half_lt_self (measureReal_poissonSwitchGaussianLimitLaw_Ioi_pos a))).mono fun _ hn ↦ hn.le
  have hF n : Measurable (F n) := measurable_poissonCountNormalizedRawSwitchBridgeRange n
  have hF₀ (n : ℕ) (p : State) : 0 ≤ F n p := poissonCountNormalizedRawSwitchBridgeRange_nonneg n p
  obtain ⟨K,hK,hB⟩ := exists_measureReal_poissonCountNormalizedRawSwitchBridgeRange_gt_le
  obtain ⟨hI,hI₂⟩ := integrable_id_and_sq_poissonCountNormalizedSwitchBridgeRangeLimitLaw
  have hLaw : Tendsto P atTop (𝓝 Q) := tendsto_conditioned_poissonSwitchRange_given_endpoint_gt a
  constructor
  · have hBound (n : ℕ) (t : ℝ) (ht : 0 < t) :
        law.real {p | t < F n p} ≤ (max 1 K)/t^2 := by
      by_cases h : t ≤ 1
      · refine measureReal_le_one.trans ((le_div_iff₀ (pow_pos ht 2)).mpr ?_)
        have hSq : t^2 ≤ 1 := by nlinarith
        exact (by simpa only [one_mul] using hSq.trans (le_max_left (1:ℝ) K))
      · have hSq : t^2 ≤ t^4 := pow_le_pow_right₀ (le_of_not_ge h) (by decide)
        exact (hB n t ht).trans ((div_le_div_of_nonneg_left hK (pow_pos ht 2) hSq).trans
          (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
    have h := tendsto_integral_conditionedObservationLaw_of_invSquare_tail law hF hF₀ E hq hMass
      (zero_le_one.trans (le_max_left 1 K)) hBound ae_poissonCountNormalizedSwitchBridgeRangeLimitLaw_nonneg
      hI measure_poissonCountNormalizedSwitchBridgeRangeLimitLaw_singleton hLaw
    rwa [integral_id_poissonCountNormalizedSwitchBridgeRangeLimitLaw] at h
  · let S (x : ℝ) := x^2
    let Q₂ := Q.map S
    have hS : Continuous S := continuous_id.pow 2
    have hG n : Measurable (fun p ↦ S (F n p)) := hS.measurable.comp (hF n)
    have hG₀ (n : ℕ) (p : State) : 0 ≤ S (F n p) := sq_nonneg _
    have hQ₂ : ∀ᵐ x ∂(Q₂:Measure ℝ), 0 ≤ x :=
      (ae_map_iff hS.measurable.aemeasurable (measurableSet_le measurable_const measurable_id)).mpr
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hI' : Integrable id (Q₂:Measure ℝ) :=
      (integrable_map_measure measurable_id.aestronglyMeasurable hS.measurable.aemeasurable).mpr hI₂
    have hNull (x : ℝ) : (Q₂:Measure ℝ) {x} = 0 := by
      change ((Q:Measure ℝ).map S) {x} = 0
      rw [Measure.map_apply hS.measurable (measurableSet_singleton _)]
      have hSub : S ⁻¹' {x} ⊆ {Real.sqrt x} ∪ {-Real.sqrt x} := by
        intro y hy
        have hSq : y^2 = x := hy
        have habs : |y| = Real.sqrt x := by rw [← hSq,Real.sqrt_sq_eq_abs]
        rcases le_total 0 y with h | h
        · exact Or.inl (by simpa only [mem_singleton_iff,abs_of_nonneg h] using habs)
        · right
          rw [mem_singleton_iff]
          linarith [abs_of_nonpos h]
      exact measure_mono_null hSub (measure_union_null
        (measure_poissonCountNormalizedSwitchBridgeRangeLimitLaw_singleton _)
        (measure_poissonCountNormalizedSwitchBridgeRangeLimitLaw_singleton _))
    have hBound (n : ℕ) (t : ℝ) (ht : 0 < t) :
        law.real {p | t < S (F n p)} ≤ K/t^2 := by
      rw [show law.real {p | t < S (F n p)} = law.real {p | Real.sqrt t < F n p} from
        measureReal_sq_gt_eq_of_nonnegative (ae_of_all _ (hF₀ n)) ht.le]
      have hh := hB n (Real.sqrt t) (Real.sqrt_pos_of_pos ht)
      rwa [show (Real.sqrt t)^4 = t^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt ht.le]] at hh
    have hLaw₂ : Tendsto (fun n ↦ conditionedObservationLaw law (hG n) (E n)) atTop (𝓝 Q₂) := by
      refine ((ProbabilityMeasure.continuous_map hS).continuousAt.tendsto.comp hLaw).congr fun n ↦ ?_
      exact map_conditionedObservationLaw law (hF n) (E n) hS.measurable
    have h := tendsto_integral_conditionedObservationLaw_of_invSquare_tail law hG hG₀ E hq hMass
      hK hBound hQ₂ hI' hNull hLaw₂
    have hTarget : (∫ x, x ∂(Q₂:Measure ℝ)) =
        (4/Real.pi)⁻¹*(poissonSwitchVarianceRate*Real.pi^2/6) := by
      change (∫ x, x ∂((Q:Measure ℝ).map S)) = _
      have hm := integral_map (μ:=(Q:Measure ℝ)) (f:=fun x : ℝ ↦ x)
        hS.measurable.aemeasurable measurable_id.aestronglyMeasurable
      exact hm.trans integral_sq_poissonCountNormalizedSwitchBridgeRangeLimitLaw
    rw [hTarget] at h
    refine h.congr fun n ↦ ?_
    have he : conditionedObservationLaw law (hG n) (E n) = (P n).map S :=
      (map_conditionedObservationLaw law (hF n) (E n) hS.measurable).symm
    rw [he,ProbabilityMeasure.toMeasure_map]
    exact integral_map (f:=fun x : ℝ ↦ x)
      hS.measurable.aemeasurable measurable_id.aestronglyMeasurable

end NHBandPoisson.PlanarPoissonSample
