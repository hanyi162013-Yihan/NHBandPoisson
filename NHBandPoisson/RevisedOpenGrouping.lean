module

public import NHBandPoisson.RevisedRingSurvivor
public import NHBandPoisson.SubsetProfileSum

/-! Group forced transverse subsets by their block counts. Both
geometries have W−1 available transverse slots per block. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {W m : ℕ}

def possibleForced (a : Fin W) (m : ℕ) := univ.filter fun r : Site W m ↦ r.2≠a

theorem possibleForced_power (a : Fin W) (m : ℕ) :
    (possibleForced a m).powerset=transverseDiagonalSubsets a := by
  ext s
  simp [possibleForced,transverseDiagonalSubsets,Finset.subset_iff]

theorem site_count (b : Fin m) :
    subsetBlockProfile (univ : Finset (Site W m)) Prod.fst b=W := by
  have h : univ.filter (fun r : Site W m ↦ r.1=b)={b} ×ˢ (univ : Finset (Fin W)) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,mem_product,mem_singleton,and_true]
  rw [subsetBlockProfile,h,card_product,card_singleton,card_univ,Fintype.card_fin,one_mul]

theorem possibleForced_count (a : Fin W) (b : Fin m) :
    subsetBlockProfile (possibleForced a m) Prod.fst b=W-1 := by
  have h : (possibleForced a m).filter (fun r ↦ r.1=b)={b} ×ˢ univ.erase a := by
    ext x
    simp only [possibleForced,mem_filter,mem_univ,true_and,mem_product,mem_singleton,mem_erase,and_true]
    exact and_comm
  rw [subsetBlockProfile,h,card_product,card_singleton,card_erase_of_mem (mem_univ a),
    card_univ,Fintype.card_fin,one_mul]

theorem surviving_count (s : Finset (Site W m)) (b : Fin m) :
    (survivingBlockRows s b).card=W-subsetBlockProfile s Prod.fst b := by
  have h := card_fiber_complement_subsetBlockProfile s Prod.fst b
  rw [site_count,Fintype.card_subtype] at h
  exact h

theorem forcedCount_profile (s : Finset (Site W m)) : forcedCount s=subsetBlockProfile s Prod.fst := by
  funext b
  rw [forcedCount,surviving_count]
  exact Nat.sub_sub_self ((card_le_card (filter_subset_filter _ (subset_univ s))).trans_eq (site_count b))

theorem forcedCount_sum (s : Finset (Site W m)) : ∑ b,forcedCount s b=s.card := by
  rw [forcedCount_profile,sum_subsetBlockProfile]

theorem sum_by_forced (a : Fin W) (F : (Fin m → ℕ) → ℝ) :
    (∑ s ∈ transverseDiagonalSubsets a,F (forcedCount s))=
      ∑ l : Fin m → Fin W,(∏ b,((W-1).choose (l b).val : ℝ))*F (fun b ↦ (l b).val) := by
  have hW := Fin.pos a
  let u := possibleForced a m
  let f (l : Fin m → Fin W) (b : Fin m) := (l b).val
  have he : subsetBlockProfiles u Prod.fst=univ.image f := by
    ext l
    rw [mem_subsetBlockProfiles_iff,mem_image]
    simp only [u,possibleForced_count,mem_univ,true_and]
    constructor
    · intro hl
      exact ⟨fun b ↦ ⟨l b,by have := hl b; omega⟩,rfl⟩
    · rintro ⟨l,rfl⟩ b
      exact Nat.le_sub_one_of_lt (l b).isLt
  simp_rw [forcedCount_profile]
  rw [← possibleForced_power,sum_powerset_groupByBlockProfile,he,Finset.sum_image
    (show Function.Injective f by intro x y h; funext b; exact Fin.ext (congrFun h b)).injOn]
  simp [possibleForced_count,f]

theorem sum_forced_factorials (a : Fin W) (x : ℝ) (F : (Fin m → ℕ) → ℝ) :
    (∑ s ∈ transverseDiagonalSubsets a,x^s.card*
      (factorialProduct (fun b ↦ (survivingBlockRows s b).card)*
        factorialProduct (fun b ↦ (survivingBlockRows s b).card-1)*F (forcedCount s)))=
    ∑ l : Fin m → Fin W,(∏ b, (((W-1).factorial:ℝ)/((l b).val.factorial:ℝ))*
      x^(l b).val*((W-(l b).val).factorial:ℝ))*F (fun b ↦ (l b).val) := by
  let G (l : Fin m → ℕ) := x^(∑ b,l b) *
    (factorialProduct (fun b ↦ W-l b)*factorialProduct (fun b ↦ W-l b-1)*F l)
  have h (s : Finset (Site W m)) : (fun b ↦ (survivingBlockRows s b).card)=
      fun b ↦ W-forcedCount s b := by
    funext b
    rw [forcedCount_profile,surviving_count]
  calc
    _ = ∑ s ∈ transverseDiagonalSubsets a,G (forcedCount s) := by
      refine sum_congr rfl fun s _ ↦ ?_
      unfold G
      rw [forcedCount_sum,← h]
      simp_rw [← show ∀ b,W-forcedCount s b=(survivingBlockRows s b).card from fun b ↦ (congrFun (h s) b).symm]
    _ = _ := by
      rw [sum_by_forced]
      refine sum_congr rfl fun l _ ↦ ?_
      have he := forced_factorials W (fun b ↦ (l b).val) (fun b ↦ (l b).isLt)
      simp only [G,prod_mul_distrib,← Finset.prod_pow_eq_pow_sum,← he]
      unfold factorialProduct
      ring

end NHBandPoisson.RevisedOpen
