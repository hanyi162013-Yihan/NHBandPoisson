module

public import NHBandPoisson.PoissonSwitchBridgeEnergyAtomless
public import NHBandPoisson.PoissonSwitchProfileEnergyMeanConvergence
public import NHBandPoisson.SwitchBridgeMaximumTail

/-! The bridge energy law has null threshold boundaries, so the
actual energy tail probabilities converge at every real threshold. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology ENNReal

namespace NHBandPoisson

open PlanarPoissonSample

theorem poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw_eval (v : Bool) :
    poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw.map (fun g ↦ g v) =
      poissonCountNormalizedSwitchBridgeEnergyLimitLaw := by
  apply ProbabilityMeasure.toMeasure_injective
  let Q := (poissonCountNormalizedSwitchBridgePathLimitLaw:Measure C(unitInterval, ℝ))
  let d (f : C(unitInterval, ℝ)) (_ : Bool) := f
  let E (f : Bool → C(unitInterval, ℝ)) (b : Bool) := unitIntervalPathEnergy (f b)
  have hd : Measurable d := (continuous_pi fun _ ↦ continuous_id).measurable
  have hE : Measurable E := Measurable.of_eval fun b ↦
    continuous_unitIntervalPathEnergy.measurable.comp (measurable_pi_apply b)
  change (((Q.map d).map E).map fun g ↦ g v) = Q.map unitIntervalPathEnergy
  rw [Measure.map_map hE hd,Measure.map_map (measurable_pi_apply v) (hE.comp hd)]
  rfl

namespace PlanarPoissonSample

theorem tendsto_measureReal_poissonCountNormalizedSwitchProfileEnergy_gt (a : ℝ) :
    Tendsto (fun n ↦ law.real {p | a < poissonCountNormalizedSwitchProfileEnergy n p}) atTop
      (𝓝 ((poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi a))) := by
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null tendsto_poissonCountNormalizedSwitchProfileEnergyLaw
    (measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton a)).congr fun n ↦ ?_
  exact congrArg ENNReal.toReal (Measure.map_apply (measurable_poissonCountNormalizedSwitchProfileEnergy n) measurableSet_Ioi)

end PlanarPoissonSample

theorem tendsto_measureReal_bandCountNormalizedSwitchProfileEnergy_gt
    (W L r : ℕ → ℕ) (s : ℕ → ℝ) (z : ℕ → ℂ)
    (hLaw : Tendsto (fun n ↦ bandJointCountNormalizedSwitchProfileEnergyLaw (W:=W n) (L:=L n) (s n) (z n) (r n))
      atTop (𝓝 poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw)) (v : Bool) (a : ℝ) :
    Tendsto (fun n ↦ (matrixLaw (W n) (L n)).real {A |
      a < bandJointCountNormalizedSwitchProfileEnergy (s n) (z n) (r n) A v}) atTop
      (𝓝 ((poissonCountNormalizedSwitchBridgeEnergyLimitLaw:Measure ℝ).real (Ioi a))) := by
  have h := (ProbabilityMeasure.continuous_map (continuous_apply v)).continuousAt.tendsto.comp hLaw
  rw [poissonDiagonalCountNormalizedSwitchBridgeEnergyLimitLaw_eval] at h
  refine (tendsto_measureReal_Ioi_of_tendsto_of_singleton_null h
    (measure_poissonCountNormalizedSwitchBridgeEnergyLimitLaw_singleton a)).congr fun n ↦ ?_
  let Y := bandJointCountNormalizedSwitchProfileEnergy (W:=W n) (L:=L n) (s n) (z n) (r n)
  let μ := matrixLaw (W n) (L n)
  have hY : Measurable Y := measurable_bandJointCountNormalizedSwitchProfileEnergy _ _ _
  change ((μ.map Y).map (fun g ↦ g v)).real (Ioi a) = μ.real {A | a < Y A v}
  rw [Measure.map_map (measurable_pi_apply v) hY]
  exact congrArg ENNReal.toReal (Measure.map_apply ((measurable_pi_apply v).comp hY) measurableSet_Ioi)

end NHBandPoisson
