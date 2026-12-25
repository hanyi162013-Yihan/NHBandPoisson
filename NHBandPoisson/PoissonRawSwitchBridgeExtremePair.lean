module

public import NHBandPoisson.PoissonRawSwitchBridgeUpperMaximum
public import NHBandPoisson.PoissonSwitchBridgeExtremePairLaw
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The two signed maxima of the actual switch count profile converge
jointly to the corresponding extrema of the continuous bridge. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

def unitDyadicExtremePair (g : unitInterval → ℝ) : ℝ × ℝ :=
  (unitDyadicUpperMaximum g,unitDyadicUpperMaximum (fun t ↦ -g t))

theorem measurable_unitDyadicExtremePair {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → unitInterval → ℝ}
    (h : ∀ m i, Measurable (fun p ↦ g p (unitDyadicGrid m i))) :
    Measurable (fun p ↦ unitDyadicExtremePair (g p)) :=
  (measurable_unitDyadicUpperMaximum h).prodMk
    (measurable_unitDyadicUpperMaximum (fun m i ↦ (h m i).neg))

theorem unitDyadicExtremePair_eq_csSup {g : unitInterval → ℝ} (h₀ : g 0 = 0)
    (hB : ∃ M : ℝ, ∀ t, |g t| ≤ M)
    (hG : ∀ t, Tendsto (fun m : ℕ ↦ g (unitDyadicLower m t)) atTop (𝓝 (g t))) :
    unitDyadicExtremePair g = (sSup (range g),sSup (range fun t ↦ -g t)) := by
  obtain ⟨M,hM⟩ := hB
  apply Prod.ext
  · exact unitDyadicUpperMaximum_eq_csSup h₀.ge ⟨M,hM⟩ hG
  · exact unitDyadicUpperMaximum_eq_csSup (g:=fun t ↦ -g t) (by simp [h₀])
      ⟨M,fun t ↦ by rw [abs_neg]; exact hM t⟩ (fun t ↦ (hG t).neg)

theorem dist_unitDyadicExtremePair_le {g : unitInterval → ℝ} {f : C(unitInterval, ℝ)}
    {ε : ℝ} (hε : 0 ≤ ε) (h₁ : f 1 = 0) (h : ∀ t, |g t-f t| ≤ ε) :
    dist (unitDyadicExtremePair g) (unitIntervalExtremePair f) ≤ ε := by
  have hPos : 0 ≤ unitIntervalSupremum f := h₁ ▸ le_unitIntervalSupremum f 1
  have hNeg : 0 ≤ unitIntervalSupremum (-f) := by
    have hAt := le_unitIntervalSupremum (-f) 1
    rwa [ContinuousMap.neg_apply,h₁,neg_zero] at hAt
  rw [Prod.dist_eq,max_le_iff]
  constructor
  · change dist (unitDyadicUpperMaximum g) (unitIntervalSupremum f) ≤ ε
    rw [Real.dist_eq]
    simpa only [max_eq_right hPos] using abs_unitDyadicUpperMaximum_sub_le hε h
  · change dist (unitDyadicUpperMaximum (fun t ↦ -g t)) (unitIntervalSupremum (-f)) ≤ ε
    rw [Real.dist_eq]
    have h' (t : unitInterval) : |(-g t)-(-f) t| ≤ ε := by
      rw [ContinuousMap.neg_apply,neg_sub_neg]
      rw [abs_sub_comm]
      exact h t
    simpa only [max_eq_right hNeg] using abs_unitDyadicUpperMaximum_sub_le hε h'

namespace PlanarPoissonSample

def poissonRawSwitchBridgeExtremePair (n : ℕ) (p : State) : ℝ × ℝ :=
  unitDyadicExtremePair (poissonRawSwitchBridgeProfile n p)

theorem measurable_poissonRawSwitchBridgeExtremePair (n : ℕ) :
    Measurable (poissonRawSwitchBridgeExtremePair n) :=
  measurable_unitDyadicExtremePair fun m i ↦ measurable_poissonRawSwitchBridgeProfile_eval n (unitDyadicGrid m i)

theorem poissonRawSwitchBridgeExtremePair_eq_csSup (n : ℕ) (p : State) :
    poissonRawSwitchBridgeExtremePair n p =
      (sSup (range fun t ↦ poissonRawSwitchBridgeProfile n p t),
       sSup (range fun t ↦ -poissonRawSwitchBridgeProfile n p t)) :=
  unitDyadicExtremePair_eq_csSup (by
    simp [poissonRawSwitchBridgeProfile_eq,poissonLineSwitchCountReal,poissonLineSwitchCount])
    (exists_abs_unitIntervalBridgeProfile_bound (exists_abs_poissonRawCenteredSwitchProfile_bound n p))
    (fun t ↦ tendsto_unitIntervalBridgeProfile_dyadicLower t (tendsto_poissonRawCenteredSwitchProfile_dyadicLower n p t))

theorem tendsto_poissonRawSwitchBridgeExtremePairLaw :
    Tendsto (fun n ↦ observationLaw law (measurable_poissonRawSwitchBridgeExtremePair n))
      atTop (𝓝 poissonSwitchBrownianBridgeExtremePairLaw) := by
  let B (n : ℕ) := unitIntervalBridge ∘ poissonInterpolatedCenteredSwitchPath n
  let F (n : ℕ) := unitIntervalExtremePair ∘ B n
  have hB n : Measurable (B n) :=
    continuous_unitIntervalBridge.measurable.comp (measurable_poissonInterpolatedCenteredSwitchPath n)
  have hF n : Measurable (F n) := continuous_unitIntervalExtremePair.measurable.comp (hB n)
  have hLaw : Tendsto (fun n ↦ observationLaw law (hF n))
      atTop (𝓝 poissonSwitchBrownianBridgeExtremePairLaw) := by
    have h := (ProbabilityMeasure.continuous_map continuous_unitIntervalExtremePair).continuousAt.tendsto.comp
      tendsto_poissonSwitchInterpolatedBridgePathLaw
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change ((law.map (poissonInterpolatedCenteredSwitchPath n)).map unitIntervalBridge).map unitIntervalExtremePair =
      law.map (F n)
    rw [Measure.map_map continuous_unitIntervalBridge.measurable (measurable_poissonInterpolatedCenteredSwitchPath n),
      Measure.map_map continuous_unitIntervalExtremePair.measurable (hB n)]
  refine tendsto_observationLaw_of_ae_eventually_dist_lt law hF measurable_poissonRawSwitchBridgeExtremePair ?_ hLaw
  filter_upwards [ae_eventually_uniform_poissonRawSwitchBridgeProfile_sub_lt] with p hp
  intro ε hε
  filter_upwards [hp (ε/2) (half_pos hε)] with n hn
  rw [dist_comm]
  exact (dist_unitDyadicExtremePair_le (half_pos hε).le (unitIntervalBridge_one _)
    (fun t ↦ (hn t).le)).trans_lt (half_lt_self hε)

theorem tendsto_measureReal_bridgeExtremePair_rectangle_of_tendsto {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure (ℝ × ℝ)} (h : Tendsto P l (𝓝 poissonSwitchBrownianBridgeExtremePairLaw))
    (u v : ℝ) :
    Tendsto (fun i ↦ (P i : Measure (ℝ × ℝ)).real (Iic u ×ˢ Iic v)) l
      (𝓝 (poissonSwitchBridgeExtremePairCDF u v)) := by
  rw [← measureReal_poissonSwitchBrownianBridgeExtremePairLaw_CDF]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
      (measure_poissonSwitchBrownianBridgeExtremePairLaw_frontier_rectangle u v))

theorem tendsto_measureReal_poissonRawSwitchBridgeExtremePair_rectangle (u v : ℝ) :
    Tendsto (fun n ↦ law.real (poissonRawSwitchBridgeExtremePair n ⁻¹' (Iic u ×ˢ Iic v))) atTop
      (𝓝 (poissonSwitchBridgeExtremePairCDF u v)) := by
  refine (tendsto_measureReal_bridgeExtremePair_rectangle_of_tendsto
    tendsto_poissonRawSwitchBridgeExtremePairLaw u v).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal
    (Measure.map_apply (measurable_poissonRawSwitchBridgeExtremePair n) (measurableSet_Iic.prod measurableSet_Iic))

end PlanarPoissonSample

end NHBandPoisson
