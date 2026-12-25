module

public import NHBandPoisson.CrossoverFreeCholeskyTimeFamily

/-! The actual free cone driver extends continuously to the
constant identity path at time zero. -/

@[expose] public noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped Topology Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "Q[" k "]" => C(unitInterval,M[k])

def crossoverFreeWeylConeTimeFamily (k : ℕ) (t : ℝ) : ProbabilityMeasure Q[k+1] :=
  (crossoverFreeCholeskyTimeFamily (fun i ↦ ((k:ℝ)-2*i)/4) k t).map (crossoverCholeskyConeReadout (k+1))

theorem continuous_crossoverFreeWeylConeTimeFamily (k : ℕ) :
    Continuous (crossoverFreeWeylConeTimeFamily k) :=
  (ProbabilityMeasure.continuous_map (continuous_crossoverCholeskyConeReadout _)).comp
    (continuous_crossoverFreeCholeskyTimeFamily _ k)

theorem crossoverFreeWeylConeTimeFamily_eq (k : ℕ) {t : ℝ} (ht : 0<t) :
    crossoverFreeWeylConeTimeFamily k t=crossoverFreeWeylConePathLaw ht k := by
  unfold crossoverFreeWeylConeTimeFamily crossoverFreeWeylConePathLaw crossoverFreeWeylCholeskyState
  rw [crossoverFreeCholeskyTimeFamily_eq ht]

theorem crossoverFreeWeylConeTimeFamily_zero (k : ℕ) :
    crossoverFreeWeylConeTimeFamily k 0=diracProba (ContinuousMap.const unitInterval (1:M[k+1])) := by
  apply ProbabilityMeasure.toMeasure_injective
  unfold crossoverFreeWeylConeTimeFamily
  rw [crossoverFreeCholeskyTimeFamily_zero,ProbabilityMeasure.toMeasure_map]
  change (Measure.dirac (crossoverCholeskyIdentityPath (k+1))).map (crossoverCholeskyConeReadout (k+1))=_
  rw [Measure.map_dirac' (continuous_crossoverCholeskyConeReadout _).measurable]
  congr 1
  apply ContinuousMap.ext
  intro t
  exact crossoverCholeskyConeReadout_evalAtIdentity (k+1) t (crossoverCholeskyIdentityPath (k+1)) ⟨rfl,rfl⟩

theorem tendsto_crossoverFreeWeylConeTimeFamily_zero (k : ℕ) :
    Tendsto (crossoverFreeWeylConeTimeFamily k) (𝓝[>] (0:ℝ))
      (𝓝 (diracProba (ContinuousMap.const unitInterval (1:M[k+1])))) := by
  rw [← crossoverFreeWeylConeTimeFamily_zero]
  exact (continuous_crossoverFreeWeylConeTimeFamily k).continuousAt.continuousWithinAt

end NHBandPoisson
