module

public import NHBandPoisson.PoissonSwitchBridgeKolmogorovLaw
public import NHBandPoisson.BulkGrowingRawSwitchBridgeMaximum
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The bridge maximum has no atoms, so weak limit laws also give
the limits of actual exceedance probabilities at every threshold. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace NHBandPoisson

open PlanarPoissonSample

theorem tendsto_measureReal_Ioi_of_tendsto_of_singleton_null {ι : Type*} {l : Filter ι}
    {P : ι → ProbabilityMeasure ℝ} {Q : ProbabilityMeasure ℝ}
    (hP : Tendsto P l (𝓝 Q)) {a : ℝ} (ha : (Q : Measure ℝ) {a} = 0) :
    Tendsto (fun i ↦ (P i : Measure ℝ).real (Ioi a)) l (𝓝 ((Q : Measure ℝ).real (Ioi a))) := by
  have hNull : (Q : Measure ℝ) (frontier (Ioi a)) = 0 := by rwa [frontier_Ioi]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hP hNull)

namespace PlanarPoissonSample

theorem tendsto_measureReal_poissonRawSwitchBridgeMaximum_gt (a : ℝ) :
    Tendsto (fun n : ℕ ↦ law.real {p | a < poissonRawSwitchBridgeMaximum n p}) atTop
      (𝓝 (poissonSwitchBridgeKolmogorovTail a)) := by
  rw [← measureReal_poissonSwitchBrownianBridgeSupremumLaw_Ioi]
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null tendsto_poissonRawSwitchBridgeMaximumLaw
    (measure_poissonSwitchBrownianBridgeSupremumLaw_singleton a)).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal (Measure.map_apply (measurable_poissonRawSwitchBridgeMaximum n) measurableSet_Ioi)

end PlanarPoissonSample

theorem poissonDiagonalSwitchBrownianBridgeSupremumLaw_eval (v : Bool) :
    poissonDiagonalSwitchBrownianBridgeSupremumLaw.map (fun g ↦ g v) =
      poissonSwitchBrownianBridgeSupremumLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let μ := (poissonSwitchBrownianPathLaw : Measure C(unitInterval, ℝ))
  let T (f : C(unitInterval, ℝ)) (_ : Bool) := ‖unitIntervalBridge f‖
  have hT : Measurable T := (continuous_pi fun _ : Bool ↦ continuous_norm.comp continuous_unitIntervalBridge).measurable
  change (μ.map T).map (fun g : Bool → ℝ ↦ g v) = (μ.map unitIntervalBridge).map norm
  rw [Measure.map_map (measurable_pi_apply v) hT,
    Measure.map_map continuous_norm.measurable continuous_unitIntervalBridge.measurable]
  rfl

theorem tendsto_measureReal_bandRawSwitchBridgeMaximum_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointRawSwitchBridgeMaximumLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalSwitchBrownianBridgeSupremumLaw))
    (v : Bool) (a : ℝ) :
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A | a < bandJointRawSwitchBridgeMaximum (s n) (z n) (r n) A v})
      atTop (𝓝 (poissonSwitchBridgeKolmogorovTail a)) := by
  have h := (ProbabilityMeasure.continuous_map (continuous_apply v)).continuousAt.tendsto.comp hLaw
  rw [poissonDiagonalSwitchBrownianBridgeSupremumLaw_eval] at h
  rw [← measureReal_poissonSwitchBrownianBridgeSupremumLaw_Ioi]
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null h
    (measure_poissonSwitchBrownianBridgeSupremumLaw_singleton a)).congr fun n ↦ ?_
  let R := bandJointRawSwitchBridgeMaximum (W:=W n) (L:=L n) (s n) (z n) (r n)
  let μ := matrixLaw (W n) (L n)
  have hR : Measurable R := measurable_bandJointRawSwitchBridgeMaximum _ _ _
  change ((μ.map R).map (fun g : Bool → ℝ ↦ g v)).real (Ioi a) = μ.real {A | a < R A v}
  rw [Measure.map_map (measurable_pi_apply v) hR]
  exact congrArg ENNReal.toReal (Measure.map_apply ((measurable_pi_apply v).comp hR) measurableSet_Ioi)

end NHBandPoisson
