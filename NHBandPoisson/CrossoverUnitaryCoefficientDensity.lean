module

public import NHBandPoisson.CrossoverUnitaryRepresentationTaylor
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Matrix coefficients of finite tensor products of the standard
unitary action and its conjugate span a dense space of compact tests. -/

@[expose] public noncomputable section

open Matrix Set Topology
open scoped Matrix.Norms.L2Operator

namespace NHBandPoisson

variable {k : ℕ}
local notation "U[" d "]" => ComplexUnitary (Fin d)

def crossoverUnitaryCoordinate (i j : Fin k) : C(U[k],ℂ) :=
  ⟨fun u ↦ u.val i j,(continuous_subtype_val.matrix_elem i j)⟩

def crossoverUnitaryCoefficientTests (k : ℕ) : Submonoid C(U[k],ℂ) :=
  let S := Set.range (fun p : Fin k×Fin k ↦ crossoverUnitaryCoordinate p.1 p.2)
  Submonoid.closure (S∪star S)

set_option maxHeartbeats 8000000 in
theorem exists_crossoverUnitaryCoefficient_of_mem [Nonempty (Fin k)] {f : C(U[k],ℂ)}
    (hf : f∈crossoverUnitaryCoefficientTests k) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Nonempty I)
      (ρ : U[k] →* ComplexUnitary I) (i j : I),
      CrossoverUnitaryTaylorBound ρ ∧ ∀ g,f g=(ρ g).val i j := by
  unfold crossoverUnitaryCoefficientTests at hf
  induction hf using Submonoid.closure_induction with
  | mem f hf =>
    rcases hf with h | h
    · rcases h with ⟨p,rfl⟩
      exact ⟨Fin k,inferInstance,inferInstance,inferInstance,MonoidHom.id U[k],p.1,p.2,
        crossoverUnitaryTaylorBound_id,fun _ ↦ rfl⟩
    · change star f∈Set.range _ at h
      obtain ⟨p,hp⟩ := h
      change crossoverUnitaryCoordinate p.1 p.2=star f at hp
      have he : star (crossoverUnitaryCoordinate p.1 p.2)=f := by rw [hp,star_star]
      rw [← he]
      exact ⟨Fin k,inferInstance,inferInstance,inferInstance,
        (ginibreUnitaryEntryConj k).toMonoidHom,p.1,p.2,
        crossoverUnitaryTaylorBound_entryConj,fun _ ↦ rfl⟩
  | one =>
    let ρ : U[k] →* ComplexUnitary (Fin 1) := 1
    refine ⟨Fin 1,inferInstance,inferInstance,inferInstance,ρ,0,0,?_,?_⟩
    · refine ⟨continuous_const,0,0,le_rfl,?_⟩
      intro u
      simp [ρ]
    · intro u
      simp [ρ]
  | mul f g _ _ hf hg =>
    obtain ⟨I,hI,hIdec,hIne,ρ,i,j,hρ,hf⟩ := hf
    obtain ⟨J,hJ,hJdec,hJne,σ,a,b,hσ,hg⟩ := hg
    refine ⟨I×J,inferInstance,inferInstance,inferInstance,ginibreUnitaryTensor ρ σ,
      (i,a),(j,b),hρ.tensor hσ,?_⟩
    intro u
    change f u*g u=(ρ u).val i j*(σ u).val a b
    rw [hf,hg]

theorem dense_crossoverUnitaryCoefficientTests_span (k : ℕ) :
    Dense (Submodule.span ℂ (crossoverUnitaryCoefficientTests k : Set C(U[k],ℂ)) : Set C(U[k],ℂ)) := by
  let S := Set.range (fun p : Fin k×Fin k ↦ crossoverUnitaryCoordinate p.1 p.2)
  let A := StarAlgebra.adjoin ℂ S
  have hA : A.SeparatesPoints := by
    intro u v huv
    by_contra! h
    apply huv
    apply Subtype.ext
    ext i j
    have hf : crossoverUnitaryCoordinate i j∈A :=
      StarAlgebra.subset_adjoin _ _ ⟨(i,j),rfl⟩
    exact h (crossoverUnitaryCoordinate i j) ⟨crossoverUnitaryCoordinate i j,hf,rfl⟩
  have hDense := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA
  have hSpan : A.toSubmodule=Submodule.span ℂ (crossoverUnitaryCoefficientTests k : Set C(U[k],ℂ)) := by
    rw [StarAlgebra.adjoin_toSubalgebra,Algebra.adjoin_eq_span]
    rfl
  rw [← hSpan]
  intro f
  change f∈(A.topologicalClosure : Set C(U[k],ℂ))
  rw [hDense]
  trivial

end NHBandPoisson
