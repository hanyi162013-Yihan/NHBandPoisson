module

public import NHBandPoisson.PoissonDirectionMixture

/-! Index the source and the rows of the refreshed block without duplication.
Deleting the source coordinate leaves exactly the rows which impose
homogeneous equations on the local solution space. -/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal Matrix

namespace NHBandPoisson

variable {W n L : ℕ}

variable {m : ℕ} {p : Fin (m+1)} {a : Fin n} {i : Site W n}

structure DirectionRows (i : Site W n) (a : Fin n) (p : Fin (m+1)) where
  sites : Fin (m+1) ↪ Site W n
  pin : sites p = i
  block : ∀ j : RowOffPin p, (sites j.val).1 = a
  cover : ∀ y : Fin W, (a,y) ∈ range sites

theorem exists_directionRows (i : Site W n) (a : Fin n) :
    ∃ m : ℕ, W ≤ m+1 ∧ ∃ p : Fin (m+1), Nonempty (DirectionRows i a p) := by
  let S := {j : Site W n // j.1 = a ∨ j = i}
  let j0 : S := ⟨i,Or.inr rfl⟩
  let : Nonempty S := ⟨j0⟩
  let g (y : Fin W) : S := ⟨(a,y),Or.inl rfl⟩
  have hg : Function.Injective g :=
    fun y z h ↦ congrArg (fun j : S ↦ j.val.2) h
  have hc : W ≤ Fintype.card S := by simpa using Fintype.card_le_of_injective g hg
  have hp : 0 < Fintype.card S := Fintype.card_pos
  obtain ⟨k,hk⟩ : ∃ k, Fintype.card S = k+1 := ⟨Fintype.card S - 1,by omega⟩
  let E := (Fintype.equivFinOfCardEq hk).symm
  let e : Fin (k+1) ↪ Site W n := E.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨k,by omega,E.symm j0,⟨⟨e,?_,?_,?_⟩⟩⟩
  · change (E (E.symm j0)).val = i
    rw [E.apply_symm_apply]
  · intro j
    refine (E j.val).property.resolve_right ?_
    intro he
    exact j.property (E.injective (by rw [E.apply_symm_apply]; exact Subtype.ext he))
  · intro y
    refine ⟨E.symm (g y),?_⟩
    change (E (E.symm (g y))).val = _
    rw [E.apply_symm_apply]

def DirectionRows.row (R : DirectionRows i a p) (j : RowOffPin p) : Fin W :=
  (R.sites j.val).2

theorem DirectionRows.site (R : DirectionRows i a p) (j : RowOffPin p) :
    R.sites j.val = (a,R.row j) := Prod.ext (R.block j) rfl

theorem DirectionRows.row_injective (R : DirectionRows i a p) : Function.Injective R.row := by
  intro j k h
  exact Subtype.ext (R.sites.injective (by rw [R.site j,R.site k,h]))

def DirectionRows.center (R : DirectionRows i a p) (j : RowOffPin p) :
    RevisedCoreIndex W a := directionCenter a (R.row j)

theorem DirectionRows.center_val (R : DirectionRows i a p) (j : RowOffPin p) :
    (R.center j).val = R.sites j.val := (R.site j).symm

def directionRestrict (e : Site W n ↪ Site W L) (a : Fin n) : RevisedCoreIndex W a ↪ Site W L :=
  (Function.Embedding.subtype _).trans e

def DirectionRows.global (R : DirectionRows i a p) (e : Site W n ↪ Site W L) :
    Fin (m+1) ↪ Site W L := R.sites.trans e

theorem DirectionRows.pin_global (R : DirectionRows i a p) (e : Site W n ↪ Site W L) :
    R.global e p = e i := congrArg e R.pin

theorem DirectionRows.global_center (R : DirectionRows i a p) (e : Site W n ↪ Site W L)
    (j : RowOffPin p) :
    R.global e j.val = directionRestrict e a (R.center j) := congrArg e (R.center_val j).symm

end NHBandPoisson

