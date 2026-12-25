module

public import NHBandPoisson.PoissonSwitchBridgeEnergyTruncation

/-! Finite products of independent Gaussians approximate the
normalized bridge energy, with a quantitative exceedance bracket. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory BigOperators ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw (N : ℕ) : ProbabilityMeasure ℝ :=
  poissonSwitchBrownianBridgePathLaw.map (fun f ↦ (4/Real.pi)⁻¹*poissonSwitchBridgeEnergyPartialSum N f)

theorem poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy :
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw =
      poissonSwitchBrownianBridgePathLaw.map (fun f ↦ (4/Real.pi)⁻¹*unitIntervalPathEnergy f) := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let c := (Real.sqrt (4/Real.pi))⁻¹
  let S (f : C(unitInterval, ℝ)) := c • f
  have hS : Continuous S := continuous_id.const_smul c
  have hc : c^2 = (4/Real.pi)⁻¹ := by unfold c; rw [inv_pow,Real.sq_sqrt (by positivity : 0 ≤ 4/Real.pi)]
  change (μ.map S).map unitIntervalPathEnergy = _
  rw [Measure.map_map continuous_unitIntervalPathEnergy.measurable hS.measurable]
  congr 1
  funext f
  change unitIntervalPathEnergy (c • f) = (4/Real.pi)⁻¹*unitIntervalPathEnergy f
  rw [unitIntervalPathEnergy_smul,hc]

set_option maxHeartbeats 1000000 in
theorem poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw_eq_finite_gaussian_sum (N : ℕ) :
    (poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw N:Measure ℝ) =
      (Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)).map
        (fun x ↦ ∑ i : Fin N, ((4/Real.pi)⁻¹*poissonSwitchBridgeSineVariance i.val)*(x i)^2) := by
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let c := (4/Real.pi)⁻¹
  let X (f : C(unitInterval, ℝ)) (i : Fin N) := poissonSwitchBridgeStandardSineCoordinate i.val f
  let T (x : Fin N → ℝ) := ∑ i : Fin N, (c*poissonSwitchBridgeSineVariance i.val)*(x i)^2
  have hX : Measurable X := Measurable.of_eval fun i ↦ measurable_poissonSwitchBridgeStandardSineCoordinate i.val
  have hT : Measurable T := Finset.measurable_fun_sum _ fun i _ ↦
    ((measurable_pi_apply i : Measurable (fun x : Fin N → ℝ ↦ x i)).pow_const 2).const_mul
      (c*poissonSwitchBridgeSineVariance i.val)
  have hInd : iIndepFun (fun i : Fin N ↦ poissonSwitchBridgeStandardSineCoordinate i.val) μ :=
    iIndepFun_poissonSwitchBridgeStandardSineCoordinate.precomp Fin.val_injective
  have hMap : μ.map X = Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1) := by
    have hXm (i : Fin N) : AEMeasurable (poissonSwitchBridgeStandardSineCoordinate i.val) μ :=
      (measurable_poissonSwitchBridgeStandardSineCoordinate i.val).aemeasurable
    refine (iIndepFun.map_fun_eq_pi_map hXm hInd).trans ?_
    congr 1
    exact funext fun i ↦ map_poissonSwitchBridgeStandardSineCoordinate i.val
  change μ.map (fun f ↦ c*poissonSwitchBridgeEnergyPartialSum N f) = (Measure.pi _).map T
  rw [← hMap,Measure.map_map hT hX]
  congr 1
  funext f
  unfold poissonSwitchBridgeEnergyPartialSum
  change c*(∑ k ∈ Finset.range N, (unitIntervalSineCoordinate k f)^2) =
    ∑ i : Fin N, (c*poissonSwitchBridgeSineVariance i.val)*(poissonSwitchBridgeStandardSineCoordinate i.val f)^2
  rw [Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun k ↦
    (c*poissonSwitchBridgeSineVariance k)*(poissonSwitchBridgeStandardSineCoordinate k f)^2)]
  apply Finset.sum_congr rfl
  intro k _
  let V := poissonSwitchBridgeSineVariance k
  have hV : 0 < V := poissonSwitchBridgeSineVariance_pos k
  change c*(unitIntervalSineCoordinate k f)^2 =
    (c*V)*(((Real.sqrt V)⁻¹)*unitIntervalSineCoordinate k f)^2
  rw [mul_pow,inv_pow,Real.sq_sqrt hV.le]
  field_simp [hV.ne']

set_option maxHeartbeats 1000000 in
theorem measureReal_poissonCountNormalizedSwitchBridgeEnergy_truncation_bracket
    {N : ℕ} (hN : 0 < N) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let Q := (poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ)
    let QN := (poissonCountNormalizedSwitchBridgeEnergyTruncatedLaw N:Measure ℝ)
    QN.real (Ioi x) ≤ Q.real (Ioi x) ∧
      Q.real (Ioi x) ≤ QN.real (Ioi (x-ε))+
        ((4/Real.pi)⁻¹*(poissonSwitchVarianceRate/(Real.pi^2*(N:ℝ))))/ε := by
  intro Q QN
  let μ := (poissonSwitchBrownianBridgePathLaw:Measure C(unitInterval, ℝ))
  let c := (4/Real.pi)⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  let E (f : C(unitInterval, ℝ)) := c*unitIntervalPathEnergy f
  let S (f : C(unitInterval, ℝ)) := c*poissonSwitchBridgeEnergyPartialSum N f
  let R (f : C(unitInterval, ℝ)) := E f-S f
  have hE : Measurable E := continuous_unitIntervalPathEnergy.measurable.const_mul c
  have hS : Measurable S := (continuous_poissonSwitchBridgeEnergyPartialSum N).measurable.const_mul c
  have hQ : Q = μ.map E := congrArg ProbabilityMeasure.toMeasure
    poissonCountNormalizedSwitchBridgeEnergyLimitLaw_eq_scaledPathEnergy
  have hQN : QN = μ.map S := rfl
  have hN₀ (f : C(unitInterval, ℝ)) : S f ≤ E f :=
    mul_le_mul_of_nonneg_left (poissonSwitchBridgeEnergyPartialSum_le N f) hc
  have hQR (t : ℝ) : Q.real (Ioi t) = μ.real {f | t < E f} := by
    rw [hQ,measureReal_def,Measure.map_apply hE measurableSet_Ioi]
    rfl
  have hQNR (t : ℝ) : QN.real (Ioi t) = μ.real {f | t < S f} := by
    rw [hQN,measureReal_def,Measure.map_apply hS measurableSet_Ioi]
    rfl
  constructor
  · rw [hQR,hQNR]
    exact measureReal_mono fun f hf ↦ (show x < S f from hf).trans_le (hN₀ f)
  · rw [hQR,hQNR]
    have hI : Integrable R μ :=
      (integrable_unitIntervalPathEnergy_and_integral_poissonSwitchBrownianBridgePathLaw.1.const_mul c).sub
        ((integrable_and_integral_poissonSwitchBridgeEnergyPartialSum N).1.const_mul c)
    have hR₀ : 0 ≤ᵐ[μ] R := ae_of_all _ fun f ↦ sub_nonneg.mpr (hN₀ f)
    have hB : (∫ f, R f ∂μ) ≤ c*(poissonSwitchVarianceRate/(Real.pi^2*(N:ℝ))) := by
      have he (f : C(unitInterval, ℝ)) : R f = c*(unitIntervalPathEnergy f-poissonSwitchBridgeEnergyPartialSum N f) := by
        dsimp [R,E,S]
        ring
      simp_rw [he,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_poissonSwitchBridgeEnergy_truncation_le hN) hc
    have hMk : μ.real {f | ε ≤ R f} ≤ (c*(poissonSwitchVarianceRate/(Real.pi^2*(N:ℝ))))/ε :=
      (le_div_iff₀ hε).mpr (by simpa only [mul_comm ε] using
        (mul_meas_ge_le_integral_of_nonneg hR₀ hI ε).trans hB)
    have hSub : {f | x < E f} ⊆ {f | x-ε < S f} ∪ {f | ε ≤ R f} := by
      intro f hf
      by_cases h : x-ε < S f
      · exact Or.inl h
      · right
        change ε ≤ E f-S f
        have hf' : x < E f := hf
        linarith [le_of_not_gt h]
    exact (measureReal_mono hSub).trans ((measureReal_union_le _ _).trans (add_le_add_right hMk _))

end NHBandPoisson.PlanarPoissonSample
