module

public import NHBandPoisson.CrossoverSourceCircleWindingStability
public import NHBandPoisson.CrossoverSourceCompactPathTightness
public import NHBandPoisson.GinibreUnitaryRepresentationAlgebra

/-! The determinant winding used in the crossover pressure is a
continuous integer-valued function of the based unitary loop. -/

@[expose] public noncomputable section

open Matrix Set
open scoped Topology Matrix.Norms.Operator

namespace NHBandPoisson

local notation "G[" k "]" => ComplexUnitary (Fin k)
local notation "M[" k "]" => Matrix (Fin k) (Fin k) ℂ
local notation "E[" k "]" => EuclideanSpace ℂ (Fin k×Fin k)
local notation "P[" k "]" => C(unitInterval,E[k])

abbrev CrossoverSourceCompactBasedLoop (k : ℕ) : Type :=
  {p : P[k] // (∀ t,p t∈range (crossoverCompactUnitaryEmbedding (k:=k))) ∧
    p 0=crossoverCompactUnitaryEmbedding (1:G[k]) ∧ p 1=crossoverCompactUnitaryEmbedding (1:G[k])}

def crossoverSourceCompactDeterminantPath {k : ℕ} (p : P[k]) : C(unitInterval,ℂ) :=
  (⟨fun A : M[k] ↦ A.det,continuous_id.matrix_det⟩ : C(M[k],ℂ)).comp
    (crossoverSourceCompactPathDecode p)

theorem continuous_crossoverSourceCompactDeterminantPath (k : ℕ) :
    Continuous (@crossoverSourceCompactDeterminantPath k) :=
  (⟨fun A : M[k] ↦ A.det,continuous_id.matrix_det⟩ : C(M[k],ℂ)).continuous_postcomp.comp
    ((⟨crossoverSourceCompactMatrixDecode k,(crossoverSourceCompactMatrixDecode k).continuous⟩ :
      C(E[k],M[k])).continuous_postcomp)

theorem crossoverSourceCompactDeterminantPath_of_embedded {k : ℕ} (p : P[k])
    (t : unitInterval) (u : G[k]) (h : p t=crossoverCompactUnitaryEmbedding u) :
    (crossoverSourceCompactDeterminantPath p) t=u.val.det := by
  change (crossoverSourceCompactMatrixDecode k (p t)).det=_
  rw [h]
  rfl

def crossoverSourceCompactDeterminantLoop {k : ℕ} (p : CrossoverSourceCompactBasedLoop k) :
    CrossoverSourceCircleLoop := by
  refine ⟨crossoverSourceCompactDeterminantPath p.val,?_,?_,?_⟩
  · rw [crossoverSourceCompactDeterminantPath_of_embedded _ _ _ p.property.2.1]
    exact Matrix.det_one
  · rw [crossoverSourceCompactDeterminantPath_of_embedded _ _ _ p.property.2.2]
    exact Matrix.det_one
  · intro t
    obtain ⟨u,hu⟩ := p.property.1 t
    rw [crossoverSourceCompactDeterminantPath_of_embedded _ _ _ hu.symm]
    exact norm_det_complexUnitary_eq_one u

theorem continuous_crossoverSourceCompactDeterminantLoop (k : ℕ) :
    Continuous (@crossoverSourceCompactDeterminantLoop k) :=
  ((continuous_crossoverSourceCompactDeterminantPath k).comp continuous_subtype_val).subtype_mk _

def crossoverSourceCompactDeterminantWinding {k : ℕ} (p : CrossoverSourceCompactBasedLoop k) : ℤ :=
  crossoverSourceCircleLoopWinding (crossoverSourceCompactDeterminantLoop p)

theorem continuous_crossoverSourceCompactDeterminantWinding (k : ℕ) :
    Continuous (@crossoverSourceCompactDeterminantWinding k) :=
  continuous_crossoverSourceCircleLoopWinding.comp (continuous_crossoverSourceCompactDeterminantLoop k)

theorem continuous_crossoverSourceCompactDeterminantWindingSign (k j : ℕ) :
    Continuous (fun p : CrossoverSourceCompactBasedLoop k ↦ (-1:ℂ)^((j:ℤ)*crossoverSourceCompactDeterminantWinding p)) :=
  (continuous_of_discreteTopology : Continuous (fun m : ℤ ↦ (-1:ℂ)^((j:ℤ)*m))).comp
    (continuous_crossoverSourceCompactDeterminantWinding k)

end NHBandPoisson
