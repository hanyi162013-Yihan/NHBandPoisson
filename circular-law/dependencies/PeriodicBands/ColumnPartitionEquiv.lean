module

public import PeriodicBands.RecurrenceRetainedColumns

/-! # Two injective, disjoint, exhaustive column lists give the actual column reindexing equivalence -/

@[expose] public section
noncomputable section
namespace PeriodicBands

def columnPartitionEquiv {κ ι γ : Type*} (f : κ → γ) (g : ι → γ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hDisjoint : ∀ i j, f i ≠ g j) (hCover : ∀ p, (∃ i, f i = p) ∨ ∃ j, g j = p) :
    (κ ⊕ ι) ≃ γ := Equiv.ofBijective (Sum.elim f g) (by
  constructor
  · intro a b hab
    cases a with
    | inl i =>
      cases b with
      | inl j => exact congrArg Sum.inl (hf hab)
      | inr j => exact False.elim (hDisjoint i j hab)
    | inr i =>
      cases b with
      | inl j => exact False.elim (hDisjoint j i hab.symm)
      | inr j => exact congrArg Sum.inr (hg hab)
  · intro p
    rcases hCover p with ⟨i, hi⟩ | ⟨j, hj⟩
    · exact ⟨Sum.inl i, hi⟩
    · exact ⟨Sum.inr j, hj⟩)

theorem column_partition_equiv_inl {κ ι γ : Type*} (f : κ → γ) (g : ι → γ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hDisjoint : ∀ i j, f i ≠ g j) (hCover : ∀ p, (∃ i, f i = p) ∨ ∃ j, g j = p) (i : κ) :
    columnPartitionEquiv f g hf hg hDisjoint hCover (Sum.inl i) = f i := rfl

theorem column_partition_equiv_inr {κ ι γ : Type*} (f : κ → γ) (g : ι → γ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hDisjoint : ∀ i j, f i ≠ g j) (hCover : ∀ p, (∃ i, f i = p) ∨ ∃ j, g j = p) (j : ι) :
    columnPartitionEquiv f g hf hg hDisjoint hCover (Sum.inr j) = g j := rfl

end PeriodicBands
