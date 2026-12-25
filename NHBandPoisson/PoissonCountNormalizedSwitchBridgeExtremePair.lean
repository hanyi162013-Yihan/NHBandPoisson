module

public import NHBandPoisson.PoissonCountNormalizedSwitchBridge
public import NHBandPoisson.PoissonRawSwitchBridgeExtremePair

/-! Observed-count normalization rescales both signed extrema by the
same inverse square root of the limiting switch rate. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

theorem smul_extremePair_csSup_eq {ι : Type*} [Nonempty ι] {g : ι → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hBound : ∃ M : ℝ, ∀ t, |g t| ≤ M) :
    c • (sSup (range g),sSup (range fun t ↦ -g t)) =
      (sSup (range fun t ↦ c*g t),sSup (range fun t ↦ -(c*g t))) := by
  obtain ⟨M,hM⟩ := hBound
  apply Prod.ext
  · exact mul_csSup_range_of_nonneg hc ⟨M,by rintro _ ⟨t,rfl⟩; exact (le_abs_self _).trans (hM t)⟩
  · change c*sSup (range fun t ↦ -g t) = _
    simp only [← mul_neg]
    exact mul_csSup_range_of_nonneg hc ⟨M,by rintro _ ⟨t,rfl⟩; exact (neg_le_abs _).trans (hM t)⟩

theorem preimage_inv_smul_Iic_prod_Iic {s : ℝ} (hs : 0 < s) (u v : ℝ) :
    (fun p : ℝ × ℝ ↦ s⁻¹ • p) ⁻¹' (Iic u ×ˢ Iic v) = Iic (u*s) ×ˢ Iic (v*s) := by
  ext p
  change (s⁻¹*p.1 ≤ u ∧ s⁻¹*p.2 ≤ v) ↔ (p.1 ≤ u*s ∧ p.2 ≤ v*s)
  simp only [inv_mul_eq_div,div_le_iff₀ hs]

namespace PlanarPoissonSample

def poissonCountNormalizedRawSwitchBridgeExtremePair (n : ℕ) (p : State) : ℝ × ℝ :=
  (Real.sqrt (poissonSwitchCountRealRate n p))⁻¹ • poissonRawSwitchBridgeExtremePair n p

theorem poissonCountNormalizedRawSwitchBridgeExtremePair_eq_csSup (n : ℕ) (p : State) :
    poissonCountNormalizedRawSwitchBridgeExtremePair n p =
      (sSup (range fun t ↦ poissonCountNormalizedRawSwitchBridgeProfile n p t),
        sSup (range fun t ↦ -poissonCountNormalizedRawSwitchBridgeProfile n p t)) := by
  rw [poissonCountNormalizedRawSwitchBridgeExtremePair,poissonRawSwitchBridgeExtremePair_eq_csSup]
  exact smul_extremePair_csSup_eq (by positivity)
    (exists_abs_unitIntervalBridgeProfile_bound (exists_abs_poissonRawCenteredSwitchProfile_bound n p))

theorem measurable_poissonCountNormalizedRawSwitchBridgeExtremePair (n : ℕ) :
    Measurable (poissonCountNormalizedRawSwitchBridgeExtremePair n) :=
  measurable_invSqrt_smul_observation
    (measurable_poissonRawSwitchBridgeExtremePair n) (measurable_poissonSwitchCountRealRate n)

def poissonCountNormalizedSwitchBridgeExtremePairLimitLaw : ProbabilityMeasure (ℝ × ℝ) :=
  poissonSwitchBrownianBridgeExtremePairLaw.map (fun p ↦ (Real.sqrt (4/Real.pi))⁻¹ • p)

theorem tendsto_poissonCountNormalizedRawSwitchBridgeExtremePairLaw :
    Tendsto (fun n ↦ observationLaw law (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n))
      atTop (𝓝 poissonCountNormalizedSwitchBridgeExtremePairLimitLaw) :=
  tendsto_observationLaw_invSqrt_smul_of_ae_tendsto_rate law
    measurable_poissonRawSwitchBridgeExtremePair measurable_poissonSwitchCountRealRate
    (by positivity) ae_tendsto_poissonLineSwitchRate_nat tendsto_poissonRawSwitchBridgeExtremePairLaw

def poissonCountNormalizedSwitchBridgeExtremePairCDF (u v : ℝ) : ℝ :=
  poissonSwitchBridgeExtremePairCDF (u*Real.sqrt (4/Real.pi)) (v*Real.sqrt (4/Real.pi))

theorem measureReal_poissonCountNormalizedSwitchBridgeExtremePairLimitLaw_CDF (u v : ℝ) :
    (poissonCountNormalizedSwitchBridgeExtremePairLimitLaw : Measure (ℝ × ℝ)).real (Iic u ×ˢ Iic v) =
      poissonCountNormalizedSwitchBridgeExtremePairCDF u v := by
  let s := Real.sqrt (4/Real.pi)
  have hs : 0 < s := by unfold s; positivity
  have hf : Measurable (fun p : ℝ × ℝ ↦ s⁻¹ • p) := (continuous_id.const_smul s⁻¹).measurable
  change ((poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ)).map
    (fun p ↦ s⁻¹ • p)).real (Iic u ×ˢ Iic v) = _
  rw [measureReal_def,Measure.map_apply hf (measurableSet_Iic.prod measurableSet_Iic),
    preimage_inv_smul_Iic_prod_Iic hs,← measureReal_def,
    measureReal_poissonSwitchBrownianBridgeExtremePairLaw_CDF]
  rfl

theorem measure_poissonCountNormalizedSwitchBridgeExtremePairLimitLaw_frontier_rectangle (u v : ℝ) :
    (poissonCountNormalizedSwitchBridgeExtremePairLimitLaw : Measure (ℝ × ℝ)) (frontier (Iic u ×ˢ Iic v)) = 0 := by
  let s := Real.sqrt (4/Real.pi)
  have hs : 0 < s := by unfold s; positivity
  let H : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.smulOfNeZero s⁻¹ (inv_ne_zero hs.ne')
  let Q := (poissonSwitchBrownianBridgeExtremePairLaw : Measure (ℝ × ℝ))
  change Q.map H (frontier (Iic u ×ˢ Iic v)) = 0
  rw [Measure.map_apply H.continuous.measurable measurableSet_frontier,H.preimage_frontier]
  change Q (frontier ((fun p : ℝ × ℝ ↦ s⁻¹ • p) ⁻¹' (Iic u ×ˢ Iic v))) = 0
  rw [preimage_inv_smul_Iic_prod_Iic hs]
  exact measure_poissonSwitchBrownianBridgeExtremePairLaw_frontier_rectangle (u*s) (v*s)

theorem tendsto_measureReal_countNormalizedBridgeExtremePair_rectangle_of_tendsto {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure (ℝ × ℝ)} (h : Tendsto P l (𝓝 poissonCountNormalizedSwitchBridgeExtremePairLimitLaw))
    (u v : ℝ) :
    Tendsto (fun i ↦ (P i : Measure (ℝ × ℝ)).real (Iic u ×ˢ Iic v)) l
      (𝓝 (poissonCountNormalizedSwitchBridgeExtremePairCDF u v)) := by
  rw [← measureReal_poissonCountNormalizedSwitchBridgeExtremePairLimitLaw_CDF]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
      (measure_poissonCountNormalizedSwitchBridgeExtremePairLimitLaw_frontier_rectangle u v))

theorem tendsto_measureReal_poissonCountNormalizedRawSwitchBridgeExtremePair_rectangle (u v : ℝ) :
    Tendsto (fun n ↦ law.real (poissonCountNormalizedRawSwitchBridgeExtremePair n ⁻¹' (Iic u ×ˢ Iic v))) atTop
      (𝓝 (poissonCountNormalizedSwitchBridgeExtremePairCDF u v)) := by
  refine (tendsto_measureReal_countNormalizedBridgeExtremePair_rectangle_of_tendsto
    tendsto_poissonCountNormalizedRawSwitchBridgeExtremePairLaw u v).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal
    (Measure.map_apply (measurable_poissonCountNormalizedRawSwitchBridgeExtremePair n)
      (measurableSet_Iic.prod measurableSet_Iic))

end PlanarPoissonSample

end NHBandPoisson
