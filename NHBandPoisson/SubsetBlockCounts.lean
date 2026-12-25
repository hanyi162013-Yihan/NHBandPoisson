module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

/-! Count labeled subset choices with prescribed block sizes. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {I B : Type*} [DecidableEq I] [Fintype B] [DecidableEq B]

def blockFilteredSubsets (u : Finset I) (block : I → B) (l : B → ℕ) : Finset (Finset I) :=
  u.powerset.filter (fun s ↦ ∀ b, (s.filter fun i ↦ block i=b).card = l b)

def blockFilteredSubsetEquiv (u : Finset I) (block : I → B) (l : B → ℕ) :
    ↥(blockFilteredSubsets u block l) ≃
      (∀ b : B, ↥((u.filter fun i ↦ block i=b).powersetCard (l b))) where
  toFun s b := ⟨s.val.filter (fun i ↦ block i=b), by
    obtain ⟨hu,hs⟩ := Finset.mem_filter.mp s.property
    apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.filter_subset_filter _ (Finset.mem_powerset.mp hu),hs b⟩⟩
  invFun f := ⟨Finset.univ.biUnion (fun b ↦ (f b).val), by
    apply Finset.mem_filter.mpr
    constructor
    · apply Finset.mem_powerset.mpr
      intro i hi
      obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f b).property).1 hb)).1
    · intro b
      have he : (Finset.univ.biUnion (fun c ↦ (f c).val)).filter (fun i ↦ block i=b) = (f b).val := by
        ext i
        constructor
        · intro hi
          obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
          obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hi
          have h : block i=c := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f c).property).1 hc)).2
          exact (h.symm.trans hb) ▸ hc
        · intro hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ b,hi⟩,
            (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f b).property).1 hi)).2⟩
      rw [he]
      exact (Finset.mem_powersetCard.mp (f b).property).2⟩
  left_inv s := by
    apply Subtype.ext
    ext i
    change i ∈ Finset.univ.biUnion (fun b ↦ s.val.filter (fun x ↦ block x=b)) ↔ i ∈ s.val
    constructor
    · intro hi
      obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_filter.mp hb).1
    · intro hi
      exact Finset.mem_biUnion.mpr ⟨block i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  right_inv f := by
    funext b
    apply Subtype.ext
    ext i
    change i ∈ (Finset.univ.biUnion (fun c ↦ (f c).val)).filter (fun j ↦ block j=b) ↔ i ∈ (f b).val
    constructor
    · intro hi
      obtain ⟨hi,hb⟩ := Finset.mem_filter.mp hi
      obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hi
      have h : block i=c := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f c).property).1 hc)).2
      exact (h.symm.trans hb) ▸ hc
    · intro hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ b,hi⟩,
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (f b).property).1 hi)).2⟩

/-- The choices of fixed numbers of labeled elements in disjoint blocks
are counted by the product of the blockwise binomial coefficients. -/
theorem card_blockFilteredSubsets (u : Finset I) (block : I → B) (l : B → ℕ) :
    (blockFilteredSubsets u block l).card =
      ∏ b : B, (u.filter fun i ↦ block i=b).card.choose (l b) := by
  have h := Fintype.card_congr (blockFilteredSubsetEquiv u block l)
  simpa only [Fintype.card_coe,Fintype.card_pi,Finset.card_powersetCard] using h

end NHBandPoisson
