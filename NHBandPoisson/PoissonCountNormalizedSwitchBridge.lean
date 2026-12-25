module

public import NHBandPoisson.PoissonRawSwitchBridgeUpperMaximum
public import NHBandPoisson.SelfNormalizedObservationLaws

/-! Normalizing by the observed total count instead of the window
length rescales the bridge by the inverse square root of the intensity. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson.PlanarPoissonSample

def poissonSwitchCountRealRate (n : ℕ) (p : State) : ℝ :=
  poissonLineSwitchCountReal (n:ℝ) p/(n:ℝ)

theorem measurable_poissonSwitchCountRealRate (n : ℕ) : Measurable (poissonSwitchCountRealRate n) :=
  ((measurable_poissonLineSwitchCount measurableSet_Ioo).ennreal_toReal).div_const _

def poissonCountNormalizedSwitchBridgePath (n : ℕ) (p : State) : C(unitInterval, ℝ) :=
  (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹ • unitIntervalBridge (poissonInterpolatedCenteredSwitchPath n p)

theorem measurable_poissonCountNormalizedSwitchBridgePath (n : ℕ) :
    Measurable (poissonCountNormalizedSwitchBridgePath n) :=
  measurable_invSqrt_smul_observation
    (continuous_unitIntervalBridge.measurable.comp (measurable_poissonInterpolatedCenteredSwitchPath n))
    (measurable_poissonSwitchCountRealRate n)

def poissonCountNormalizedSwitchBridgePathLimitLaw : ProbabilityMeasure C(unitInterval, ℝ) :=
  poissonSwitchBrownianBridgePathLaw.map (fun f ↦ (Real.sqrt (4/Real.pi))⁻¹ • f)

theorem tendsto_poissonCountNormalizedSwitchBridgePathLaw :
    Tendsto (fun n : ℕ ↦ observationLaw law (measurable_poissonCountNormalizedSwitchBridgePath n)) atTop
      (𝓝 poissonCountNormalizedSwitchBridgePathLimitLaw) := by
  let F (n : ℕ) := unitIntervalBridge ∘ poissonInterpolatedCenteredSwitchPath n
  have hF n : Measurable (F n) :=
    continuous_unitIntervalBridge.measurable.comp (measurable_poissonInterpolatedCenteredSwitchPath n)
  have hLaw : Tendsto (fun n ↦ observationLaw law (hF n)) atTop (𝓝 poissonSwitchBrownianBridgePathLaw) := by
    refine tendsto_poissonSwitchInterpolatedBridgePathLaw.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (law.map (poissonInterpolatedCenteredSwitchPath n)).map unitIntervalBridge = law.map (F n)
    rw [Measure.map_map continuous_unitIntervalBridge.measurable (measurable_poissonInterpolatedCenteredSwitchPath n)]
  exact tendsto_observationLaw_invSqrt_smul_of_ae_tendsto_rate law hF
    measurable_poissonSwitchCountRealRate (by positivity) ae_tendsto_poissonLineSwitchRate_nat hLaw

def poissonCountNormalizedRawSwitchBridgeProfile (n : ℕ) (p : State) (t : unitInterval) : ℝ :=
  (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹*poissonRawSwitchBridgeProfile n p t

theorem poissonCountNormalizedRawSwitchBridgeProfile_eq {n : ℕ} (p : State) (t : unitInterval)
    (hn : 0 < n) (hN : 0 < poissonLineSwitchCountReal (n:ℝ) p) :
    poissonCountNormalizedRawSwitchBridgeProfile n p t =
      Real.sqrt (poissonLineSwitchCountReal (n:ℝ) p)*
        (poissonLineSwitchCountReal ((t:ℝ)*(n:ℝ)) p/poissonLineSwitchCountReal (n:ℝ) p-(t:ℝ)) := by
  rw [poissonCountNormalizedRawSwitchBridgeProfile,poissonRawSwitchBridgeProfile_eq]
  exact observedCount_invSqrt_mul_bridge_eq hN (by exact_mod_cast hn) _ _

def poissonCountNormalizedRawSwitchBridgeUpperMaximum (n : ℕ) (p : State) : ℝ :=
  (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹*poissonRawSwitchBridgeUpperMaximum n p

theorem poissonCountNormalizedRawSwitchBridgeUpperMaximum_eq_csSup (n : ℕ) (p : State) :
    poissonCountNormalizedRawSwitchBridgeUpperMaximum n p =
      sSup (range fun t : unitInterval ↦ poissonCountNormalizedRawSwitchBridgeProfile n p t) := by
  have hB := exists_abs_unitIntervalBridgeProfile_bound (exists_abs_poissonRawCenteredSwitchProfile_bound n p)
  change ∃ M : ℝ, ∀ t : unitInterval, |poissonRawSwitchBridgeProfile n p t| ≤ M at hB
  obtain ⟨M,hM⟩ := hB
  have hUpper : BddAbove (range fun t : unitInterval ↦ poissonRawSwitchBridgeProfile n p t) :=
    ⟨M,by rintro _ ⟨t,rfl⟩; exact (le_abs_self _).trans (hM t)⟩
  rw [poissonCountNormalizedRawSwitchBridgeUpperMaximum,poissonRawSwitchBridgeUpperMaximum_eq_csSup]
  exact mul_csSup_range_of_nonneg (by positivity) hUpper

theorem measurable_poissonCountNormalizedRawSwitchBridgeUpperMaximum (n : ℕ) :
    Measurable (poissonCountNormalizedRawSwitchBridgeUpperMaximum n) :=
  measurable_invSqrt_smul_observation
    (measurable_poissonRawSwitchBridgeUpperMaximum n) (measurable_poissonSwitchCountRealRate n)

def poissonCountNormalizedRawSwitchBridgeUpperMaximumLimitLaw : ProbabilityMeasure ℝ :=
  poissonSwitchBrownianBridgeUpperMaximumLaw.map (fun x ↦ (Real.sqrt (4/Real.pi))⁻¹*x)

theorem tendsto_poissonCountNormalizedRawSwitchBridgeUpperMaximumLaw :
    Tendsto (fun n : ℕ ↦ observationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeUpperMaximum n))
      atTop (𝓝 poissonCountNormalizedRawSwitchBridgeUpperMaximumLimitLaw) :=
  tendsto_observationLaw_invSqrt_smul_of_ae_tendsto_rate law
    measurable_poissonRawSwitchBridgeUpperMaximum measurable_poissonSwitchCountRealRate
    (by positivity) ae_tendsto_poissonLineSwitchRate_nat tendsto_poissonRawSwitchBridgeUpperMaximumLaw

theorem measureReal_poissonCountNormalizedRawSwitchBridgeUpperMaximumLimitLaw_Ioi {a : ℝ} (ha : 0 ≤ a) :
    (poissonCountNormalizedRawSwitchBridgeUpperMaximumLimitLaw:Measure ℝ).real (Ioi a) =
      Real.exp (-(2*(4/Real.pi)*a^2)/poissonSwitchVarianceRate) := by
  let L := 4/Real.pi
  have hL : 0 < L := by unfold L; positivity
  have he : (fun x : ℝ ↦ (Real.sqrt L)⁻¹*x) ⁻¹' Ioi a = Ioi (a*Real.sqrt L) := by
    ext x
    change a < (Real.sqrt L)⁻¹*x ↔ a*Real.sqrt L < x
    rw [inv_mul_eq_div,lt_div_iff₀ (Real.sqrt_pos_of_pos hL)]
  have hM : Measurable (fun x : ℝ ↦ (Real.sqrt L)⁻¹*x) := measurable_id.const_mul _
  change ((poissonSwitchBrownianBridgeUpperMaximumLaw:Measure ℝ).map
    (fun x : ℝ ↦ (Real.sqrt L)⁻¹*x)).real (Ioi a) = _
  rw [measureReal_def,Measure.map_apply hM measurableSet_Ioi,he,← measureReal_def,
    measureReal_poissonSwitchBrownianBridgeUpperMaximumLaw_Ioi (mul_nonneg ha (Real.sqrt_nonneg _))]
  congr 2
  rw [mul_pow,Real.sq_sqrt hL.le]
  unfold L
  ring

end NHBandPoisson.PlanarPoissonSample
