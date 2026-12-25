module

public import NHBandPoisson.CrossoverCriticalLagArithmetic
public import NHBandPoisson.CrossoverPositiveWalkWords
public import NHBandPoisson.CrossoverPositiveCubicContraction

/-! Component matches for a pair of walks depend only on their
directions. Site assignments enter through the lag factors. -/

@[expose] public section

namespace NHBandPoisson

local notation "U[" k "]" => (Fin 3→Fin k)
local notation "S" => (Fin 3→Fin 2)
local notation "Π₃" => Equiv.Perm (Fin 3)

def crossoverPositiveCubicWalkCrossingRational {k : ℕ} (u u' : U[k]) (σ : Π₃) : ℚ :=
  crossoverPositiveCubicCrossingRational (crossoverPositiveWalkWord u (fun _ ↦ 0))
    (crossoverPositiveWalkWord u' (fun _ ↦ 0)) u u' σ

theorem crossoverPositiveCubicCrossingRational_eq_walk {k : ℕ}
    (u u' : U[k]) (a b : S) (σ : Π₃) :
    crossoverPositiveCubicCrossingRational (crossoverPositiveWalkWord u a)
      (crossoverPositiveWalkWord u' b) u u' σ=crossoverPositiveCubicWalkCrossingRational u u' σ := by
  simp only [crossoverPositiveCubicWalkCrossingRational,crossoverPositiveCubicCrossingRational,
    crossoverPositiveCrossingEntryRational,crossoverPositiveWalkWord_shape]

def crossoverPositiveCubicWalkCrossingTerm {k : ℕ} (u u' : U[k]) (a b : S)
    (p : Π₃×ℚ) : CrossoverCriticalRootAlgebra :=
  algebraMap ℚ CrossoverCriticalRootAlgebra p.2*
    crossoverCriticalLagArithmetic (crossoverPositiveCubicCrossingOffset
      (crossoverPositiveWalkWord u a) (crossoverPositiveWalkWord u' b) p.1)

theorem crossoverPositiveCubicWalkCrossingTerm_zero {k : ℕ} (u u' : U[k]) (a b : S)
    (p : Π₃×ℚ) (h : p.2=0) :
    crossoverPositiveCubicWalkCrossingTerm u u' a b p=0 := by
  simp [crossoverPositiveCubicWalkCrossingTerm,h]

end NHBandPoisson
