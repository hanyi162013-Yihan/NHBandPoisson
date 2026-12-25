module

public import NHBandPoisson.GinibreUnitaryWeylModes
public import Mathlib.Data.Finset.Sort
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

/-! Every injective integer tuple has a unique increasing rearrangement.
This allows a symmetric series that vanishes on collisions to be summed
over increasing tuples. -/

@[expose] public noncomputable section

open Function
open scoped BigOperators

namespace NHBandPoisson

variable {k : ℕ}
local notation "F" => Fin k
local notation "W" => GinibreWeylMode k
local notation "P" => Equiv.Perm F
local notation "D" => {a : F → ℤ // Function.Injective a}

def ginibrePermuteWeylMode (p : W × P) : D :=
  ⟨p.1.val ∘ p.2,p.1.property.injective.comp p.2.injective⟩

theorem ginibrePermuteWeylMode_bijective : Function.Bijective (ginibrePermuteWeylMode (k:=k)) := by
  constructor
  · intro a b he
    have h (i : F) : a.1.val (a.2 i) = b.1.val (b.2 i) :=
      congrFun (congrArg Subtype.val he) i
    have h' (i : F) : a.1.val i = b.1.val (b.2 (a.2.symm i)) := by simpa using h (a.2.symm i)
    have hmono : StrictMono (b.2 ∘ a.2.symm) := by
      intro i j hij
      apply b.1.property.lt_iff_lt.mp
      change b.1.val (b.2 (a.2.symm i)) < b.1.val (b.2 (a.2.symm j))
      rw [← h' i,← h' j]
      exact a.1.property hij
    have ha : a.1=b.1 := by
      apply Subtype.ext
      funext i
      have hi := hmono.apply_eq (x:=i)
      exact (h' i).trans (congrArg b.1.val hi)
    refine Prod.ext ha (Equiv.ext fun i ↦ ?_)
    have heq := h i
    rw [ha] at heq
    exact b.1.property.injective heq
  · intro a
    classical
    let s := Finset.univ.image a.val
    have hs : s.card=k := by
      rw [Finset.card_image_of_injective _ a.property,Finset.card_univ,Fintype.card_fin]
    let e := s.orderIsoOfFin hs
    let z (i : F) : s := ⟨a.val i, Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
    have hb : Function.Bijective z := by
      refine ⟨fun i j hz ↦ a.property (congrArg Subtype.val hz),?_⟩
      intro w
      obtain ⟨i,_,hi⟩ := Finset.mem_image.mp w.property
      exact ⟨i,Subtype.ext hi⟩
    let w : W := ⟨fun i ↦ (e i).val,e.strictMono⟩
    let p : P := (Equiv.ofBijective z hb).trans e.toEquiv.symm
    refine ⟨(w,p),Subtype.ext ?_⟩
    funext i
    change (e (e.symm (z i))).val = a.val i
    rw [e.apply_symm_apply]

def ginibreWeylFrequencySorting : W × P ≃ D :=
  Equiv.ofBijective ginibrePermuteWeylMode ginibrePermuteWeylMode_bijective

theorem tsum_ginibreIntegerTuple_eq_factorial_mul_sorted (f : (F → ℤ) → ℂ)
    (hs : Summable f)
    (hperm : ∀ (a : F → ℤ) (p : P), f (a ∘ p)=f a)
    (hzero : ∀ a : F → ℤ, ¬Function.Injective a → f a=0) :
    (∑' a : F → ℤ, f a) = (k.factorial:ℂ)*∑' a : W, f a.val := by
  classical
  have hS : Function.support f ⊆ {a | Function.Injective a} :=
    fun a ha ↦ by by_contra hn; exact ha (hzero a hn)
  let e : W × P ≃ D := ginibreWeylFrequencySorting
  have hD : Summable (fun a : D ↦ f a.val) := hs.comp_injective Subtype.val_injective
  have hE : Summable (fun p : W × P ↦ f (e p).val) := e.summable_iff.mpr hD
  rw [← tsum_subtype_eq_of_support_subset hS]
  change (∑' a : D, f a.val) = _
  rw [← e.tsum_eq (fun a : D ↦ f a.val),hE.tsum_prod]
  have h (a : W) : (∑' p : P, f (e (a,p)).val) = (k.factorial:ℂ)*f a.val := by
    change (∑' p : P, f (a.val ∘ p)) = _
    simp_rw [hperm]
    rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
      Fintype.card_fin,nsmul_eq_mul]
  simp_rw [h,tsum_mul_left]

end NHBandPoisson
