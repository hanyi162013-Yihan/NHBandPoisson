module

public import NHBandPoisson.PoissonRawSwitchBridgeProfile
public import NHBandPoisson.PoissonRawSwitchMaximum

/-! The maximum absolute discrepancy from the observed endpoint line
converges to the Brownian bridge supremum. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson

theorem exists_abs_unitIntervalBridgeProfile_bound {g : unitInterval → ℝ}
    (hB : ∃ M : ℝ, ∀ t : unitInterval, |g t| ≤ M) :
    ∃ M : ℝ, ∀ t : unitInterval, |unitIntervalBridgeProfile g t| ≤ M := by
  obtain ⟨M,hM⟩ := hB
  refine ⟨2*M,fun t ↦ ?_⟩
  have h := abs_unitIntervalBridgeProfile_sub_le (f:=g) (g:=fun _ ↦ 0) (ε:=M)
    (fun t ↦ by simpa only [sub_zero] using hM t) t
  simpa only [unitIntervalBridgeProfile,mul_zero,sub_zero] using h

theorem tendsto_unitIntervalBridgeProfile_dyadicLower {g : unitInterval → ℝ}
    (t : unitInterval) (hG : Tendsto (fun m : ℕ ↦ g (unitDyadicLower m t)) atTop (𝓝 (g t))) :
    Tendsto (fun m : ℕ ↦ unitIntervalBridgeProfile g (unitDyadicLower m t)) atTop
      (𝓝 (unitIntervalBridgeProfile g t)) := by
  have ht : Tendsto (fun m : ℕ ↦ (unitDyadicLower m t:ℝ)) atTop (𝓝 (t:ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_unitDyadicLower t)
  exact hG.sub (ht.mul_const (g 1))

theorem unitDyadicAbsSup_bridgeProfile_eq_csSup {g : unitInterval → ℝ}
    (hB : ∃ M : ℝ, ∀ t : unitInterval, |g t| ≤ M)
    (hG : ∀ t : unitInterval, Tendsto (fun m : ℕ ↦ g (unitDyadicLower m t)) atTop (𝓝 (g t))) :
    unitDyadicAbsSup (unitIntervalBridgeProfile g) =
      sSup (range fun t : unitInterval ↦ |unitIntervalBridgeProfile g t|) :=
  unitDyadicAbsSup_eq_csSup (exists_abs_unitIntervalBridgeProfile_bound hB)
    (fun t ↦ tendsto_unitIntervalBridgeProfile_dyadicLower t (hG t))

namespace PlanarPoissonSample

def poissonRawSwitchBridgeMaximum (n : ℕ) (p : State) : ℝ :=
  unitDyadicAbsSup (poissonRawSwitchBridgeProfile n p)

theorem measurable_poissonRawSwitchBridgeMaximum (n : ℕ) :
    Measurable (poissonRawSwitchBridgeMaximum n) :=
  measurable_unitDyadicAbsSup (fun m i ↦ measurable_poissonRawSwitchBridgeProfile_eval n (unitDyadicGrid m i))

theorem poissonRawSwitchBridgeMaximum_eq_csSup (n : ℕ) (p : State) :
    poissonRawSwitchBridgeMaximum n p =
      sSup (range fun t : unitInterval ↦ |poissonRawSwitchBridgeProfile n p t|) :=
  unitDyadicAbsSup_bridgeProfile_eq_csSup (exists_abs_poissonRawCenteredSwitchProfile_bound n p)
    (tendsto_poissonRawCenteredSwitchProfile_dyadicLower n p)

def poissonSwitchBrownianBridgeSupremumLaw : ProbabilityMeasure ℝ :=
  poissonSwitchBrownianBridgePathLaw.map (fun f : C(unitInterval, ℝ) ↦ ‖f‖)

theorem tendsto_poissonRawSwitchBridgeMaximumLaw :
    Tendsto (fun n : ℕ ↦ observationLaw law (measurable_poissonRawSwitchBridgeMaximum n))
      atTop (𝓝 poissonSwitchBrownianBridgeSupremumLaw) := by
  let F (n : ℕ) (p : State) := ‖unitIntervalBridge (poissonInterpolatedCenteredSwitchPath n p)‖
  have hB n := continuous_unitIntervalBridge.measurable.comp (measurable_poissonInterpolatedCenteredSwitchPath n)
  have hF n : Measurable (F n) := continuous_norm.measurable.comp (hB n)
  have hL : Tendsto (fun n ↦ observationLaw law (hF n)) atTop (𝓝 poissonSwitchBrownianBridgeSupremumLaw) := by
    have h := (ProbabilityMeasure.continuous_map continuous_norm).continuousAt.tendsto.comp
      tendsto_poissonSwitchInterpolatedBridgePathLaw
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change ((law.map (poissonInterpolatedCenteredSwitchPath n)).map unitIntervalBridge).map norm = law.map (F n)
    rw [Measure.map_map continuous_unitIntervalBridge.measurable (measurable_poissonInterpolatedCenteredSwitchPath n),
      Measure.map_map continuous_norm.measurable (hB n)]
    rfl
  refine tendsto_observationLaw_of_ae_eventually_dist_lt law hF measurable_poissonRawSwitchBridgeMaximum ?_ hL
  filter_upwards [ae_eventually_uniform_poissonRawSwitchBridgeProfile_sub_lt] with p hp
  intro ε hε
  filter_upwards [hp (ε/2) (half_pos hε)] with n hn
  rw [dist_comm,Real.dist_eq]
  exact (abs_unitDyadicAbsSup_sub_norm_le (half_pos hε).le (fun t ↦ (hn t).le)).trans_lt (half_lt_self hε)

end PlanarPoissonSample

end NHBandPoisson
