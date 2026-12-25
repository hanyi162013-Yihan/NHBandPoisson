module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Lattice

/-! The occupants of disjoint cells can be matched once their
finite cardinalities agree. -/

@[expose] public section

noncomputable section

open Set

namespace NHBandPoisson

universe u

open scoped Classical in
theorem exists_equiv_of_equal_cell_card {X I : Type*} {J K : Type u} [Fintype J] [Fintype K]
    (x : J→X) (y : K→X) {C : I→Set X}
    (hDis : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (hx : ∀ j,∃ i,x j∈C i) (hy : ∀ j,∃ i,y j∈C i)
    (hCard : ∀ i,Fintype.card {j // x j∈C i}=Fintype.card {j // y j∈C i}) :
    ∃ e : J≃K,∀ j,∃ i,x j∈C i ∧ y (e j)∈C i := by
  choose f hf using hx
  choose g hg using hy
  have hLabel {A : Type u} {z : A→X} {l : A→I} (hl : ∀ a,z a∈C (l a))
      (a : A) (i : I) : l a=i ↔ z a∈C i := by
    refine ⟨fun h ↦ h ▸ hl a,?_⟩
    intro hz
    by_contra hne
    exact (Set.disjoint_left.mp (hDis hne)) (hl a) hz
  let E (i : I) : {j // f j=i}≃{j // g j=i} :=
    (Equiv.subtypeEquivRight fun j ↦ hLabel hf j i).trans
      ((Fintype.equivOfCardEq (hCard i)).trans (Equiv.subtypeEquivRight fun j ↦ hLabel hg j i).symm)
  refine ⟨Equiv.ofFiberEquiv E,fun j ↦ ⟨f j,hf j,?_⟩⟩
  exact (hLabel hg _ _).mp (Equiv.ofFiberEquiv_map E j)

end NHBandPoisson
