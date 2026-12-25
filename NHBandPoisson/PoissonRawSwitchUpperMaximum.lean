module

public import NHBandPoisson.PoissonRawSwitchMaximum
public import NHBandPoisson.PoissonSwitchBrownianUpperMaximum
public import NHBandPoisson.UnitDyadicUpperMaximum

/-! The largest upward deviation of the actual count converges to
the absolute value of the Gaussian endpoint. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace NHBandPoisson.PlanarPoissonSample

def poissonRawCenteredSwitchUpperMaximum (n : ℕ) (p : State) : ℝ :=
  unitDyadicUpperMaximum (fun t ↦ poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p)

theorem measurable_poissonRawCenteredSwitchUpperMaximum (n : ℕ) :
    Measurable (poissonRawCenteredSwitchUpperMaximum n) :=
  measurable_unitDyadicUpperMaximum (fun _ _ ↦ measurable_poissonCenteredSwitchIncrement _ _ _)

theorem poissonRawCenteredSwitchUpperMaximum_eq_csSup (n : ℕ) (p : State) :
    poissonRawCenteredSwitchUpperMaximum n p =
      sSup (range fun t : unitInterval ↦ poissonCenteredSwitchIncrement 0 (t:ℝ) (n:ℝ) p) := by
  apply unitDyadicUpperMaximum_eq_csSup
  · change 0 ≤ poissonCenteredSwitchIncrement 0 0 (n:ℝ) p
    rw [poissonCenteredSwitchIncrement_eq le_rfl (Nat.cast_nonneg _) p]
    simp [poissonSwitchCountRealBetween,poissonLineSwitchCount]
  · exact exists_abs_poissonRawCenteredSwitchProfile_bound n p
  · exact tendsto_poissonRawCenteredSwitchProfile_dyadicLower n p

theorem poissonSwitchBrownianPathLaw_map_nonnegativeSupremum :
    poissonSwitchBrownianPathLaw.map (fun f : C(unitInterval, ℝ) ↦ max 0 (unitIntervalSupremum f)) =
      poissonSwitchGaussianLimitLaw.map (fun x : ℝ ↦ |x|) := by
  rw [← poissonSwitchBrownianPathLaw_map_upperMaximum]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.map_congr
  filter_upwards [ae_poissonSwitchBrownianPathLaw_eval_zero] with f hf
  have h := le_unitIntervalSupremum f 0
  rw [hf] at h
  exact max_eq_right h

theorem tendsto_poissonRawCenteredSwitchUpperMaximumLaw :
    Tendsto (fun n : ℕ ↦ observationLaw law (measurable_poissonRawCenteredSwitchUpperMaximum n))
      atTop (𝓝 (poissonSwitchGaussianLimitLaw.map (fun x : ℝ ↦ |x|))) := by
  let T (f : C(unitInterval, ℝ)) := max 0 (unitIntervalSupremum f)
  let F (n : ℕ) (p : State) := T (poissonInterpolatedCenteredSwitchPath n p)
  have hT : Continuous T := continuous_const.max continuous_unitIntervalSupremum
  have hF n : Measurable (F n) := hT.measurable.comp (measurable_poissonInterpolatedCenteredSwitchPath n)
  have hL : Tendsto (fun n ↦ observationLaw law (hF n)) atTop
      (𝓝 (poissonSwitchGaussianLimitLaw.map (fun x : ℝ ↦ |x|))) := by
    have h := (ProbabilityMeasure.continuous_map hT).continuousAt.tendsto.comp
      tendsto_poissonInterpolatedCenteredSwitchPathLaw
    rw [show poissonSwitchBrownianPathLaw.map T = _ from poissonSwitchBrownianPathLaw_map_nonnegativeSupremum] at h
    refine h.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (law.map (poissonInterpolatedCenteredSwitchPath n)).map T = law.map (F n)
    rw [Measure.map_map hT.measurable (measurable_poissonInterpolatedCenteredSwitchPath n)]
    rfl
  refine tendsto_observationLaw_of_ae_eventually_dist_lt law hF measurable_poissonRawCenteredSwitchUpperMaximum ?_ hL
  filter_upwards [ae_eventually_uniform_poissonInterpolatedCenteredSwitchPath_sub_lt] with p hp
  intro ε hε
  filter_upwards [hp (ε/2) (half_pos hε)] with n hn
  rw [dist_comm,Real.dist_eq]
  exact (abs_unitDyadicUpperMaximum_sub_le (half_pos hε).le
    (fun t ↦ by rw [abs_sub_comm]; exact (hn t).le)).trans_lt (half_lt_self hε)

end NHBandPoisson.PlanarPoissonSample
