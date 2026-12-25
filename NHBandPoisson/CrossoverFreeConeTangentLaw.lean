module

public import NHBandPoisson.CrossoverFreeCholeskyTangentCoordinates
public import NHBandPoisson.CrossoverFreeConeTerminalTransition

/-! The normalized endpoint coordinates describe the actual free
cone terminal law after rescaling into the Cholesky chart. -/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k
local notation "Z[" k "]" => X[k+1]×Y[k]

theorem crossoverFreeWeylConeTerminalLaw_eq_scaled_tangent_coordinates {T : ℝ} (hT : 0<T) (k : ℕ) :
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    crossoverFreeWeylConeTerminalLaw hT k=
      ((crossoverFreeCholeskyTangentCoordinates v k T).map Prod.snd).map
        (fun p ↦ crossoverConeFromCholeskyTerminalState (k+1)
          (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale (Real.sqrt T) k p))) := by
  intro v
  let μ := crossoverFreeCholeskyTangentCoordinates v k T
  let C := crossoverConeFromCholeskyTerminalState (k+1)
  let F (p : Y[k]) := C (crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointScale (Real.sqrt T) k p))
  let A (f : X[k+1]) := crossoverCholeskyConeReadout (k+1) f
  let E (f : C(unitInterval,M[k+1])) := f 1
  have hA : Measurable A := (continuous_crossoverCholeskyConeReadout (k+1)).measurable
  have hE : Measurable E := (continuous_eval_const (1:unitInterval)).measurable
  have hF : Measurable F := ((continuous_crossoverConeFromCholeskyTerminalState (k+1)).comp
    ((continuous_crossoverCholeskyStateFromEndpoints k).comp
      (continuous_crossoverCholeskyEndpointScale (Real.sqrt T) k))).measurable
  have hμ := crossoverFreeCholeskyTangentCoordinates_map_state hT v k
  apply ProbabilityMeasure.toMeasure_injective
  simp only [crossoverFreeWeylConeTerminalLaw,crossoverFreeWeylConePathLaw,crossoverFreeWeylCholeskyState]
  change (((crossoverFreeCholeskyState hT v k).map A).map E:Measure M[k+1])=((μ.map Prod.snd).map F:Measure M[k+1])
  rw [← hμ]
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hE hA,Measure.map_map (hE.comp hA) measurable_fst,Measure.map_map hF measurable_snd]
  apply Measure.map_congr
  filter_upwards [ae_crossoverFreeCholeskyTangentCoordinates_terminal v k T] with p hp
  exact congrArg C hp

end NHBandPoisson
