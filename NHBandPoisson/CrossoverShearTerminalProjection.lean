module

public import NHBandPoisson.CrossoverFreeGaussianRingPathLimit
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Once its regression coefficients converge uniformly, terminal
conditioning is a continuous operation on the weighted paths. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace NHBandPoisson

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
local notation "P" => C(unitInterval,E)
local notation "R" => C(unitInterval,E →L[𝕜] E)

def crossoverTerminalRegressionPath (A : R) (f : P) : P :=
  f-⟨fun t ↦ A t (f 1),A.continuous.clm_apply (continuous_const (y:=f 1))⟩

theorem crossoverTerminalRegressionPath_apply (A : R) (f : P) (t : unitInterval) :
    crossoverTerminalRegressionPath A f t=f t-A t (f 1) := rfl

theorem crossoverTerminalRegressionPath_at_one (A : R) (f : P)
    (hA : A 1=ContinuousLinearMap.id 𝕜 E) : crossoverTerminalRegressionPath A f 1=0 := by
  rw [crossoverTerminalRegressionPath_apply,hA,ContinuousLinearMap.id_apply,sub_self]

theorem continuous_crossoverTerminalRegressionPath :
    Continuous (fun p : R×P ↦ crossoverTerminalRegressionPath p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  let T := (R×P)×unitInterval
  have hA : Continuous (fun p : T ↦ p.1.1 p.2) :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
  have hf : Continuous (fun p : T ↦ p.1.2 p.2) :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have h₁ : Continuous (fun p : T ↦ p.1.2 (1:unitInterval)) :=
    (continuous_eval_const (1:unitInterval)).comp (continuous_snd.comp continuous_fst)
  change Continuous (fun p : T ↦ p.1.2 p.2-p.1.1 p.2 (p.1.2 1))
  exact hf.sub (hA.clm_apply h₁)

theorem tendsto_crossoverTerminalRegressionPathLaw
    [CompleteSpace E] [SecondCountableTopology E]
    {α : Type*} {L : Filter α} (A : α→R) (μ : α→ProbabilityMeasure P)
    {A₀ : R} {μ₀ : ProbabilityMeasure P}
    (hA : Tendsto A L (𝓝 A₀)) (hμ : Tendsto μ L (𝓝 μ₀)) :
    Tendsto (fun n ↦ (μ n).map (crossoverTerminalRegressionPath (A n))) L
      (𝓝 (μ₀.map (crossoverTerminalRegressionPath A₀))) :=
  (continuous_probabilityMeasure_map_of_joint_continuous
    continuous_crossoverTerminalRegressionPath).continuousAt.tendsto.comp (hA.prodMk_nhds hμ)

end NHBandPoisson
