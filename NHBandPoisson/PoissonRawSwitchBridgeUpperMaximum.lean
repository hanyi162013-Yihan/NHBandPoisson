module

public import NHBandPoisson.PoissonRawSwitchBridgeMaximum
public import NHBandPoisson.PoissonSwitchBridgeUpperMaximum
public import NHBandPoisson.UnitDyadicUpperMaximum

/-! The largest upward discrepancy from the observed line has the
one-sided Brownian bridge maximum law. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem unitIntervalBridge_supremum_nonneg (f : C(unitInterval, ℝ)) :
    0 ≤ unitIntervalSupremum (unitIntervalBridge f) := by
  have h := le_unitIntervalSupremum (unitIntervalBridge f) 1
  rwa [unitIntervalBridge_one] at h

theorem abs_unitDyadicUpperMaximum_bridgeProfile_sub_le {g : unitInterval → ℝ} {f : C(unitInterval, ℝ)}
    {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ t : unitInterval, |g t-f t| ≤ ε) :
    |unitDyadicUpperMaximum (unitIntervalBridgeProfile g)-unitIntervalSupremum (unitIntervalBridge f)| ≤ 2*ε := by
  have hB (t : unitInterval) : |unitIntervalBridgeProfile g t-unitIntervalBridge f t| ≤ 2*ε := by
    rw [unitIntervalBridge_apply]
    exact abs_unitIntervalBridgeProfile_sub_le h t
  have h' := abs_unitDyadicUpperMaximum_sub_le (mul_nonneg (by norm_num) hε) hB
  rwa [max_eq_right (unitIntervalBridge_supremum_nonneg f)] at h'

namespace PlanarPoissonSample

def poissonRawSwitchBridgeUpperMaximum (n : ℕ) (p : State) : ℝ :=
  unitDyadicUpperMaximum (poissonRawSwitchBridgeProfile n p)

theorem measurable_poissonRawSwitchBridgeUpperMaximum (n : ℕ) :
    Measurable (poissonRawSwitchBridgeUpperMaximum n) :=
  measurable_unitDyadicUpperMaximum (fun m i ↦ measurable_poissonRawSwitchBridgeProfile_eval n (unitDyadicGrid m i))

theorem poissonRawSwitchBridgeUpperMaximum_eq_csSup (n : ℕ) (p : State) :
    poissonRawSwitchBridgeUpperMaximum n p =
      sSup (range fun t : unitInterval ↦ poissonRawSwitchBridgeProfile n p t) := by
  apply unitDyadicUpperMaximum_eq_csSup
  · simp [poissonRawSwitchBridgeProfile_eq,poissonLineSwitchCountReal,poissonLineSwitchCount]
  · exact exists_abs_unitIntervalBridgeProfile_bound (exists_abs_poissonRawCenteredSwitchProfile_bound n p)
  · exact fun t ↦ tendsto_unitIntervalBridgeProfile_dyadicLower t
      (tendsto_poissonRawCenteredSwitchProfile_dyadicLower n p t)

theorem tendsto_poissonRawSwitchBridgeUpperMaximumLaw :
    Tendsto (fun n : ℕ ↦ observationLaw law (measurable_poissonRawSwitchBridgeUpperMaximum n))
      atTop (𝓝 poissonSwitchBrownianBridgeUpperMaximumLaw) := by
  let F (n : ℕ) (p : State) := unitIntervalSupremum (unitIntervalBridge (poissonInterpolatedCenteredSwitchPath n p))
  have hB n := continuous_unitIntervalBridge.measurable.comp (measurable_poissonInterpolatedCenteredSwitchPath n)
  have hF n : Measurable (F n) := continuous_unitIntervalSupremum.measurable.comp (hB n)
  have hL : Tendsto (fun n ↦ observationLaw law (hF n)) atTop (𝓝 poissonSwitchBrownianBridgeUpperMaximumLaw) := by
    have h := (ProbabilityMeasure.continuous_map continuous_unitIntervalSupremum).continuousAt.tendsto.comp
      tendsto_poissonSwitchInterpolatedBridgePathLaw
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change ((law.map (poissonInterpolatedCenteredSwitchPath n)).map unitIntervalBridge).map unitIntervalSupremum = law.map (F n)
    rw [Measure.map_map continuous_unitIntervalBridge.measurable (measurable_poissonInterpolatedCenteredSwitchPath n),
      Measure.map_map continuous_unitIntervalSupremum.measurable (hB n)]
    rfl
  refine tendsto_observationLaw_of_ae_eventually_dist_lt law hF measurable_poissonRawSwitchBridgeUpperMaximum ?_ hL
  filter_upwards [ae_eventually_uniform_poissonRawSwitchBridgeProfile_sub_lt] with p hp
  intro ε hε
  filter_upwards [hp (ε/2) (half_pos hε)] with n hn
  rw [dist_comm,Real.dist_eq]
  have h := abs_unitDyadicUpperMaximum_sub_le (half_pos hε).le (fun t ↦ (hn t).le)
  rw [max_eq_right (unitIntervalBridge_supremum_nonneg _)] at h
  exact h.trans_lt (half_lt_self hε)

end PlanarPoissonSample

end NHBandPoisson
