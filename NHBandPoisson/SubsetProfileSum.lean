module

public import NHBandPoisson.SubsetBlockCounts
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic

/-! Regroup a labeled subset sum by its vector of block counts. -/

@[expose] public section

open scoped BigOperators

namespace NHBandPoisson

variable {I B : Type*} [DecidableEq I] [Fintype B] [DecidableEq B]

def subsetBlockProfile (s : Finset I) (block : I → B) (b : B) : ℕ :=
  (s.filter (fun i ↦ block i=b)).card

omit [DecidableEq I] in
theorem sum_subsetBlockProfile (s : Finset I) (block : I → B) : ∑ b, subsetBlockProfile s block b = s.card := by
  have h := Finset.sum_fiberwise_of_maps_to' (g := block) (s := s) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))
  simpa [subsetBlockProfile] using h

noncomputable def subsetBlockProfiles (u : Finset I) (block : I → B) : Finset (B → ℕ) :=
  u.powerset.image (fun s ↦ subsetBlockProfile s block)

theorem mem_subsetBlockProfiles_iff (u : Finset I) (block : I → B) (l : B → ℕ) :
    l ∈ subsetBlockProfiles u block ↔ ∀ b, l b ≤ subsetBlockProfile u block b := by
  constructor
  · intro h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
    intro b
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.mem_powerset.mp hs))
  · intro hl
    have hc : 0 < (blockFilteredSubsets u block l).card := by
      rw [card_blockFilteredSubsets]
      exact Finset.prod_pos fun b _ ↦ Nat.choose_pos (hl b)
    obtain ⟨s,hs⟩ := Finset.card_pos.mp hc
    obtain ⟨hu,h⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_image.mpr ⟨s,hu,funext h⟩

theorem sum_powerset_groupByBlockProfile (u : Finset I) (block : I → B) (weight : (B → ℕ) → ℝ) :
    ∑ s ∈ u.powerset, weight (subsetBlockProfile s block) =
      ∑ l ∈ subsetBlockProfiles u block, (∏ b, (subsetBlockProfile u block b).choose (l b) : ℕ) * weight l := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to' (g := fun s ↦ subsetBlockProfile s block)
    (t := subsetBlockProfiles u block) (fun s hs ↦ Finset.mem_image_of_mem _ hs) weight]
  apply Finset.sum_congr rfl
  intro l _
  have hCard : (blockFilteredSubsets u block l).card = ∏ b, (subsetBlockProfile u block b).choose (l b) :=
    card_blockFilteredSubsets u block l
  have hF : u.powerset.filter (fun s ↦ subsetBlockProfile s block=l) = blockFilteredSubsets u block l := by
    ext s
    simp only [blockFilteredSubsets,Finset.mem_filter,and_congr_right_iff]
    intro _
    rw [funext_iff]
    rfl
  rw [hF,Finset.sum_const,nsmul_eq_mul,hCard]

omit [DecidableEq I] [Fintype B] in

theorem card_fiber_subsetBlockProfile (s : Finset I) (block : I → B) (b : B) :
    Fintype.card {i : ↥s // block i.val=b} = subsetBlockProfile s block b := by
  let e : {i : ↥s // block i.val=b} ≃ ↥(s.filter fun i ↦ block i=b) :=
    { toFun := fun i ↦ ⟨i.val.val,Finset.mem_filter.mpr ⟨i.val.property,i.property⟩⟩
      invFun := fun i ↦ ⟨⟨i.val,(Finset.mem_filter.mp i.property).1⟩,(Finset.mem_filter.mp i.property).2⟩
      left_inv := fun i ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun i ↦ Subtype.ext rfl }
  rw [Fintype.card_congr e,Fintype.card_coe]
  rfl

omit [Fintype B] in

theorem card_fiber_complement_subsetBlockProfile [Fintype I]
    (s : Finset I) (block : I → B) (b : B) :
    Fintype.card {i : {j : I // j ∉ s} // block i.val=b} =
      subsetBlockProfile Finset.univ block b - subsetBlockProfile s block b := by
  let e : {i : {j : I // j ∉ s} // block i.val=b} ≃ {i : ↥sᶜ // block i.val=b} :=
    (Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_compl.symm)).subtypeEquiv (fun _ ↦ Iff.rfl)
  rw [Fintype.card_congr e,card_fiber_subsetBlockProfile]
  unfold subsetBlockProfile
  have h : (sᶜ.filter fun i ↦ block i=b) = Finset.univ.filter (fun i ↦ block i=b) \ s.filter (fun i ↦ block i=b) := by
    ext i
    by_cases hi : block i=b <;> simp [hi]
  rw [h,Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ (Finset.subset_univ s))]

end NHBandPoisson
