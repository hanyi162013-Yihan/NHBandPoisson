module

public import NHBandPoisson.PoissonSwitchFunctionalGaussianLimit
public import NHBandPoisson.UnitIntervalBridge

/-! Endpoint centering turns the switch paths into Brownian bridges
with the same variance rate. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology ProbabilityTheory

namespace NHBandPoisson

def unitIntervalBridgeEvalLinear {k : ℕ} (t : Fin (k+1) → unitInterval) :
    (Fin (k+1) → ℝ) →L[ℝ] (Fin (k+1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R:=ℝ) i-
    (t i:ℝ) • ContinuousLinearMap.proj (R:=ℝ) (Fin.last k)

theorem unitIntervalBridgeEvalLinear_apply {k : ℕ} (t : Fin (k+1) → unitInterval)
    (x : Fin (k+1) → ℝ) (i : Fin (k+1)) :
    unitIntervalBridgeEvalLinear t x i = x i-(t i:ℝ)*x (Fin.last k) := rfl

namespace PlanarPoissonSample

def poissonSwitchBrownianBridgePathLaw : ProbabilityMeasure C(unitInterval, ℝ) :=
  poissonSwitchBrownianPathLaw.map unitIntervalBridge

def poissonSwitchInterpolatedBridgePathLaw (n : ℕ) : ProbabilityMeasure C(unitInterval, ℝ) :=
  (poissonInterpolatedCenteredSwitchPathLaw n).map unitIntervalBridge

theorem tendsto_poissonSwitchInterpolatedBridgePathLaw :
    Tendsto poissonSwitchInterpolatedBridgePathLaw atTop (𝓝 poissonSwitchBrownianBridgePathLaw) :=
  (ProbabilityMeasure.continuous_map continuous_unitIntervalBridge).continuousAt.tendsto.comp
    tendsto_poissonInterpolatedCenteredSwitchPathLaw

theorem poissonSwitchBrownianBridgePathLaw_eval {k : ℕ} (t : Fin (k+1) → unitInterval)
    (hT : Monotone t) (h₀ : t 0 = 0) (h₁ : t (Fin.last k) = 1) :
    poissonSwitchBrownianBridgePathLaw.map (poissonInterpolatedSwitchPathEval t) =
      (poissonCumulativeSwitchBrownianLaw (fun i ↦ (t i:ℝ))).map (unitIntervalBridgeEvalLinear t) := by
  rw [← poissonSwitchBrownianPathLaw_eval t hT h₀]
  apply ProbabilityMeasure.toMeasure_injective
  let μ : Measure C(unitInterval, ℝ) := poissonSwitchBrownianPathLaw
  let b := unitIntervalBridge
  let e := poissonInterpolatedSwitchPathEval t
  let D := unitIntervalBridgeEvalLinear t
  have he := (continuous_poissonInterpolatedSwitchPathEval t).measurable
  have hb := continuous_unitIntervalBridge.measurable
  have hD := D.continuous.measurable
  change (μ.map b).map e = (μ.map e).map D
  rw [Measure.map_map he hb,Measure.map_map hD he]
  congr 1
  funext f i
  change unitIntervalBridge f (t i) = unitIntervalBridgeEvalLinear t (e f) i
  rw [unitIntervalBridge_apply,unitIntervalBridgeEvalLinear_apply]
  simp only [e,poissonInterpolatedSwitchPathEval,h₁]

end PlanarPoissonSample

end NHBandPoisson
