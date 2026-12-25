module

public import NHBandPoisson.RevisedRingMultiplicity
public import NHBandPoisson.RingBlockRotation
public import Mathlib.Combinatorics.Hall.Finite

/-! Hall's theorem supplies column owners for the amplitude slots.
The extra spectral direction is paid for by the growth of every proper
nonempty cyclic neighborhood under one further shift. -/

@[expose] public noncomputable section

open Finset
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {n : ℕ} [NeZero n] {r : Fin n → Fin n} {t : Fin n → Fin (n+1)}

def ownedAxes (b : Fin n) : Finset (Fin n) := {b,b-1}
def slotNeighbors (b : Fin n) : Finset (Fin n) := {b,b-1,b+1}

theorem mem_slotNeighbors (a b : Fin n) :
    a ∈ slotNeighbors b ↔ Adjacent b a := by
  rw [adjacent_iff_add_one]
  simp only [slotNeighbors,mem_insert,mem_singleton,eq_sub_iff_add_eq]
  tauto

theorem closed_shift (S : Finset (Fin n)) (hS : S.Nonempty) (hc : ∀ b ∈ S, b+1 ∈ S) :
    S=univ := by
  obtain ⟨b,hb⟩ := hS
  have h (k : ℕ) : b+(k:Fin n) ∈ S := by
    induction k with
    | zero => simpa using hb
    | succ k ih => simpa only [Nat.cast_succ,← add_assoc] using hc _ ih
  refine eq_univ_of_forall fun i ↦ ?_
  simpa only [Fin.cast_val_eq_self,add_sub_cancel] using h (i-b).val

theorem axis_hall (ht : Function.Injective t)
    (hp : ∀ i, t i = 0 ∨ ∃ e ∈ ownedAxes (r i), t i = e.succ)
    (S : Finset (Fin n)) :
    S.card ≤ (S.biUnion (fun i ↦ slotNeighbors (r i))).card := by
  by_cases hs : S.Nonempty
  · let T := S.biUnion (fun i ↦ ownedAxes (r i))
    let N := S.biUnion (fun i ↦ slotNeighbors (r i))
    have hT : T.Nonempty := by
      obtain ⟨i,hi⟩ := hs
      exact ⟨r i,mem_biUnion.mpr ⟨i,hi,by simp [ownedAxes]⟩⟩
    have hsub : T ⊆ N := by
      intro a ha
      obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
      exact mem_biUnion.mpr ⟨i,hi,by simp [ownedAxes] at ha; simp [slotNeighbors]; tauto⟩
    rcases hsub.eq_or_ssubset with he|hstrict
    · have hc : ∀ a ∈ T, a+1 ∈ T := by
        intro a ha
        rw [he]
        obtain ⟨i,hi,ha⟩ := mem_biUnion.mp ha
        refine mem_biUnion.mpr ⟨i,hi,?_⟩
        simp only [ownedAxes,mem_insert,mem_singleton] at ha
        rcases ha with rfl|rfl <;> simp [slotNeighbors]
      change S.card ≤ N.card
      rw [← he,closed_shift T hT hc]
      exact card_le_card (subset_univ _)
    · have hin : S.image t ⊆ insert 0 (T.image Fin.succ) := by
        intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        rcases hp i with h|⟨e,he,h⟩
        · exact mem_insert.mpr (Or.inl h)
        · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨e,mem_biUnion.mpr ⟨i,hi,he⟩,h.symm⟩))
      have hcard := card_le_card hin
      rw [card_image_of_injective _ ht,card_insert_of_notMem (by simp),card_image_of_injective _ (Fin.succ_injective n)] at hcard
      exact hcard.trans (card_lt_card hstrict)
  · simp [not_nonempty_iff_eq_empty.mp hs]

theorem slot_owners (ht : Function.Injective t)
    (hp : ∀ i, t i = 0 ∨ ∃ e ∈ ownedAxes (r i), t i = e.succ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, Adjacent (r i) (σ i) := by
  obtain ⟨f,hf,h⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun i ↦ slotNeighbors (r i))).mp (axis_hall ht hp)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),
    fun i ↦ (mem_slotNeighbors _ _).mp (h i)⟩

end NHBandPoisson.RevisedRing
