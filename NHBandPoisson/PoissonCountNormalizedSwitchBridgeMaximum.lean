module

public import NHBandPoisson.PoissonCountNormalizedSwitchBridge
public import NHBandPoisson.SwitchBridgeMaximumTail

/-! The empirical switch proportion discrepancy has a two-sided limit
with the Brownian bridge scale adjusted by the observed count rate. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonCountNormalizedRawSwitchBridgeMaximum (n : ℕ) (p : State) : ℝ :=
  (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹*poissonRawSwitchBridgeMaximum n p

theorem poissonCountNormalizedRawSwitchBridgeMaximum_eq_csSup (n : ℕ) (p : State) :
    poissonCountNormalizedRawSwitchBridgeMaximum n p =
      sSup (range fun t : unitInterval ↦ |poissonCountNormalizedRawSwitchBridgeProfile n p t|) := by
  obtain ⟨M,hM⟩ := exists_abs_unitIntervalBridgeProfile_bound (exists_abs_poissonRawCenteredSwitchProfile_bound n p)
  let c := (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hUpper : BddAbove (range fun t : unitInterval ↦ |poissonRawSwitchBridgeProfile n p t|) :=
    ⟨M,by rintro _ ⟨t,rfl⟩; exact hM t⟩
  rw [poissonCountNormalizedRawSwitchBridgeMaximum,poissonRawSwitchBridgeMaximum_eq_csSup]
  change c*sSup (range fun t : unitInterval ↦ |poissonRawSwitchBridgeProfile n p t|) =
    sSup (range fun t : unitInterval ↦ |c*poissonRawSwitchBridgeProfile n p t|)
  simp only [abs_mul,abs_of_nonneg hc]
  exact mul_csSup_range_of_nonneg hc hUpper

theorem measurable_poissonCountNormalizedRawSwitchBridgeMaximum (n : ℕ) :
    Measurable (poissonCountNormalizedRawSwitchBridgeMaximum n) :=
  measurable_invSqrt_smul_observation
    (measurable_poissonRawSwitchBridgeMaximum n) (measurable_poissonSwitchCountRealRate n)

def poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw : ProbabilityMeasure ℝ :=
  poissonSwitchBrownianBridgeSupremumLaw.map (fun x ↦ (Real.sqrt (4/Real.pi))⁻¹*x)

theorem tendsto_poissonCountNormalizedRawSwitchBridgeMaximumLaw :
    Tendsto (fun n ↦ observationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeMaximum n))
      atTop (𝓝 poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw) :=
  tendsto_observationLaw_invSqrt_smul_of_ae_tendsto_rate law
    measurable_poissonRawSwitchBridgeMaximum measurable_poissonSwitchCountRealRate
    (by positivity) ae_tendsto_poissonLineSwitchRate_nat tendsto_poissonRawSwitchBridgeMaximumLaw

theorem poissonCountNormalizedSwitchBridgePathLimitLaw_map_norm :
    poissonCountNormalizedSwitchBridgePathLimitLaw.map (fun f ↦ ‖f‖) =
      poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianBridgePathLaw : Measure C(unitInterval, ℝ))
  let c := (Real.sqrt (4/Real.pi))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  have hF : Measurable (fun f : C(unitInterval, ℝ) ↦ c • f) := continuous_id.const_smul c |>.measurable
  have hG : Measurable (fun x : ℝ ↦ c*x) := measurable_id.const_mul c
  change (μ.map (fun f ↦ c • f)).map norm = (μ.map norm).map (fun x ↦ c*x)
  rw [Measure.map_map continuous_norm.measurable hF,Measure.map_map hG continuous_norm.measurable]
  congr 1
  funext f
  simp only [comp_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]

def poissonCountNormalizedSwitchBridgeKolmogorovTail (a : ℝ) : ℝ :=
  poissonSwitchBridgeKolmogorovTail (a*Real.sqrt (4/Real.pi))

theorem measureReal_poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw_Ioi (a : ℝ) :
    (poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw : Measure ℝ).real (Ioi a) =
      poissonCountNormalizedSwitchBridgeKolmogorovTail a := by
  let s := Real.sqrt (4/Real.pi)
  have hs : 0 < s := by unfold s; positivity
  have he : (fun x : ℝ ↦ s⁻¹*x) ⁻¹' Ioi a = Ioi (a*s) := by
    ext x
    change a < s⁻¹*x ↔ a*s < x
    rw [inv_mul_eq_div,lt_div_iff₀ hs]
  have hM : Measurable (fun x : ℝ ↦ s⁻¹*x) := measurable_id.const_mul _
  change ((poissonSwitchBrownianBridgeSupremumLaw : Measure ℝ).map (fun x : ℝ ↦ s⁻¹*x)).real (Ioi a) = _
  rw [measureReal_def,Measure.map_apply hM measurableSet_Ioi,he,← measureReal_def,
    measureReal_poissonSwitchBrownianBridgeSupremumLaw_Ioi]
  rfl

theorem measure_poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw_singleton (a : ℝ) :
    (poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw : Measure ℝ) {a} = 0 := by
  let s := Real.sqrt (4/Real.pi)
  have hs : 0 < s := by unfold s; positivity
  have he : (fun x : ℝ ↦ s⁻¹*x) ⁻¹' {a} = {a*s} := by
    ext x
    change s⁻¹*x = a ↔ x = a*s
    rw [inv_mul_eq_div,div_eq_iff hs.ne']
  have hM : Measurable (fun x : ℝ ↦ s⁻¹*x) := measurable_id.const_mul _
  change ((poissonSwitchBrownianBridgeSupremumLaw : Measure ℝ).map (fun x : ℝ ↦ s⁻¹*x)) {a} = 0
  rw [Measure.map_apply hM (measurableSet_singleton _),he,
    measure_poissonSwitchBrownianBridgeSupremumLaw_singleton]

theorem tendsto_measureReal_poissonCountNormalizedRawSwitchBridgeMaximum_gt (a : ℝ) :
    Tendsto (fun n : ℕ ↦ law.real {p | a < poissonCountNormalizedRawSwitchBridgeMaximum n p}) atTop
      (𝓝 (poissonCountNormalizedSwitchBridgeKolmogorovTail a)) := by
  rw [← measureReal_poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw_Ioi]
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null
    tendsto_poissonCountNormalizedRawSwitchBridgeMaximumLaw
    (measure_poissonCountNormalizedRawSwitchBridgeMaximumLimitLaw_singleton a)).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal
    (Measure.map_apply (measurable_poissonCountNormalizedRawSwitchBridgeMaximum n) measurableSet_Ioi)

end NHBandPoisson.PlanarPoissonSample
