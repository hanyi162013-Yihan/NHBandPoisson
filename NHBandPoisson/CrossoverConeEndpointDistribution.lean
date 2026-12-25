module

public import NHBandPoisson.CrossoverCholeskyEndpointReadout

/-! The free Weyl Cholesky construction gives the cone endpoint
as the image of its Euclidean sequential endpoint density.
The zero coordinate corresponds to the identity of the cone. -/

@[expose] public noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory Matrix.Norms.Elementwise

namespace NHBandPoisson

local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "X[" k "]" => C(unitInterval,Fin k→ℝ)×C(unitInterval,Fin k→Fin k→ℂ)
local notation "S[" k "]" => (Fin k→ℝ)×M[k]
local notation "V[" k "]" => C(unitInterval,EuclideanSpace ℝ (Fin k×Fin 2))
local notation "Y[" k "]" => crossoverCholeskyEndpointSpace k

def crossoverConeFromCholeskyTerminalState (k : ℕ) (a : S[k]) : M[k] :=
  crossoverCholeskyConeReadout k (ContinuousMap.const unitInterval a.1,ContinuousMap.const unitInterval a.2) 1

theorem continuous_crossoverConeFromCholeskyTerminalState (k : ℕ) :
    Continuous (crossoverConeFromCholeskyTerminalState k) := by
  let J (a : S[k]) : X[k] := (ContinuousMap.const unitInterval a.1,ContinuousMap.const unitInterval a.2)
  have hJ : Continuous J := by
    apply Continuous.prodMk
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : S[k]×unitInterval ↦ p.1.1)
      exact continuous_fst.fst
    · apply ContinuousMap.continuous_of_continuous_uncurry
      change Continuous (fun p : S[k]×unitInterval ↦ p.1.2)
      exact continuous_fst.snd
  exact (continuous_eval_const (1:unitInterval)).comp
    ((continuous_crossoverCholeskyConeReadout k).comp hJ)

theorem crossoverCholeskyStateFromEndpoints_zero (k : ℕ) :
    crossoverCholeskyStateFromEndpoints k (crossoverCholeskyEndpointZero k)=(0,(1:M[k+1])) := by
  induction k with
  | zero =>
    apply Prod.ext
    · rfl
    · ext i j
      have hij : i=j := by
        apply Fin.ext
        have hi := i.isLt
        have hj := j.isLt
        omega
      subst j
      change (Real.exp 0:ℂ)=(1:M[1]) i i
      simp
  | succ k ih =>
    unfold crossoverCholeskyEndpointZero crossoverCholeskyStateFromEndpoints
    rw [ih]
    let x : X[k+1] := (ContinuousMap.const unitInterval 0,ContinuousMap.const unitInterval (1:M[k+1]))
    have hx : crossoverCholeskyStateEvalAtIdentity (k+1) 1 x := ⟨rfl,rfl⟩
    have h := crossoverCholeskyStateEvalAtIdentity_extend (k+1) 1 x hx 0 rfl (0:V[k+1]) rfl
    exact Prod.ext h.1 h.2

theorem crossoverConeFromCholeskyTerminalState_zero (k : ℕ) :
    crossoverConeFromCholeskyTerminalState k (0,1)=1 := by
  apply crossoverCholeskyConeReadout_evalAtIdentity
  exact ⟨rfl,rfl⟩

theorem map_crossoverFreeWeylConePathLaw_terminal_density {T : ℝ} (hT : 0<T) (k : ℕ) :
    let v (i : ℕ) := ((k:ℝ)-2*i)/4
    (crossoverFreeWeylConePathLaw hT k:Measure C(unitInterval,M[k+1])).map (fun f ↦ f 1)=
      ((crossoverCholeskyEndpointVolume k).withDensity
        (fun p ↦ (crossoverCholeskyEndpointDensityKernel hT v k p) Set.univ)).map
          (crossoverConeFromCholeskyTerminalState (k+1) ∘ crossoverCholeskyStateFromEndpoints k) := by
  intro v
  let C := crossoverCholeskyConeReadout (k+1)
  let E (f : C(unitInterval,M[k+1])) := f 1
  let H := crossoverConeFromCholeskyTerminalState (k+1)
  let J := crossoverCholeskyTerminalState (k+1)
  have hC : Measurable C := (continuous_crossoverCholeskyConeReadout _).measurable
  have hE : Measurable E := (continuous_eval_const (1:unitInterval)).measurable
  have hH : Measurable H := (continuous_crossoverConeFromCholeskyTerminalState _).measurable
  have hJ : Measurable J := (continuous_crossoverCholeskyTerminalState _).measurable
  have hEq : E ∘ C=H ∘ J := rfl
  unfold crossoverFreeWeylConePathLaw crossoverFreeWeylCholeskyState
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_map hE hC,hEq,
    ← Measure.map_map hH hJ,map_crossoverFreeCholeskyState_terminal,
    Measure.map_map hH (measurable_crossoverCholeskyStateFromEndpoints k)]

end NHBandPoisson
