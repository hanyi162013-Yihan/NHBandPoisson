module

public import NHBandPoisson.RevisedRingFunctional

/-! An augmented-table version of the transverse switch in C.4.
Move a monomial mark back into its originating column. All choices then
have the same margins. The factorial ratio is the count of that cell, so
zero cells need no boundary convention for the cutoff. -/

@[expose] public noncomputable section

open Finset MvPolynomial
open NHBandPoisson.RevisedRing

namespace NHBandPoisson.RevisedOpen

variable {I : Type*} [DecidableEq I]

abbrev Table (I : Type*) := I → I → ℕ

def raiseCell (i j : I) (B : Table I) (u v : I) :=
  B u v + if u = i ∧ v = j then 1 else 0

def lowerCell (i j : I) (B : Table I) (u v : I) :=
  B u v - if u = i ∧ v = j then 1 else 0

def extraColumn (t : I → ℕ) (j : I) (v : I) := t v + if v = j then 1 else 0

theorem lower_raise (i j : I) (B : Table I) : lowerCell i j (raiseCell i j B) = B := by
  funext u v
  simp [lowerCell,raiseCell]

theorem raise_lower {i j : I} {B : Table I} (h : 0 < B i j) :
    raiseCell i j (lowerCell i j B) = B := by
  funext u v
  unfold raiseCell lowerCell
  apply Nat.sub_add_cancel
  split
  · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    exact h
  · exact Nat.zero_le _

theorem lower_comm (i j k l : I) (B : Table I) :
    lowerCell i j (lowerCell k l B) = lowerCell k l (lowerCell i j B) := by
  funext u v
  simp only [lowerCell, Nat.sub_sub, add_comm]

variable [Fintype I] {P : I → I → Prop} [DecidableRel P] {i j : I}
  {a t : I → ℕ} {d : I →₀ ℕ} {B : Table I}

/-- Cutoff-free summation domain for a fixed monomial d. -/
def monomialTables (P : I → I → Prop) [DecidableRel P] (a t : I → ℕ)
    (d : I →₀ ℕ) : Finset (Table I) :=
  if ∀ i, d i ≤ a i then canonicalSupportedTables (fun i ↦ a i - d i) t P else ∅

theorem mem_monomialTables :
    B ∈ monomialTables P a t d ↔
      (∀ u, (∑ v, B u v) + d u = a u) ∧
      (∀ v, ∑ u, B u v = t v) ∧ (∀ u v, ¬P u v → B u v = 0) := by
  unfold monomialTables
  split
  · next h =>
      rw [mem_canonicalSupportedTables]
      apply and_congr_left'
      apply forall_congr'
      intro i
      have := h i
      omega
  · next h =>
      simp only [notMem_empty, false_iff]
      rintro ⟨he,-⟩
      exact h fun i ↦ by have := he i; omega

theorem raise_mem_iff (hij : P i j) :
    raiseCell i j B ∈ monomialTables P a (extraColumn t j) d ↔
      B ∈ monomialTables P a t (d + Finsupp.single i 1) := by
  rw [mem_monomialTables,mem_monomialTables]
  apply and_congr
  · apply forall_congr'
    intro u
    by_cases h : u = i
    · subst u
      simp [raiseCell, sum_add_distrib]
      omega
    · simp [raiseCell, h, Finsupp.single_eq_of_ne h]
  apply and_congr
  · apply forall_congr'
    intro v
    by_cases h : v = j <;> simp [raiseCell, extraColumn, h, sum_add_distrib]
  · apply forall_congr'
    intro u
    apply forall_congr'
    intro v
    apply forall_congr'
    intro huv
    have h : ¬(u=i ∧ v=j) := by rintro ⟨rfl,rfl⟩; contradiction
    simp [raiseCell,h]

theorem raise_weight (i j : I) (B : Table I) :
    tableWeight (raiseCell i j B) * ((B i j : ℝ) + 1) = tableWeight B := by
  let F (D : Table I) (p : I × I) := ((D p.1 p.2).factorial : ℝ)
  have h (p : I × I) :
      F (raiseCell i j B) p = F B p * (if p=(i,j) then (B i j:ℝ)+1 else 1) := by
    obtain ⟨u,v⟩ := p
    by_cases he : u=i ∧ v=j
    · obtain ⟨rfl,rfl⟩ := he
      simp [F,raiseCell,Nat.factorial_succ,mul_comm]
    · simp [F,raiseCell,he]
  have he := prod_congr (rfl : univ = univ) (fun p _ ↦ h p)
  rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ _)] at he
  change (∏ p, F (raiseCell i j B) p)⁻¹ * _ = (∏ p, F B p)⁻¹
  rw [he, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]

def compensate (i j : I) (χ : Table I → ℝ) (B : Table I) : ℝ :=
  (B i j : ℝ) * χ (lowerCell i j B)

theorem compensate_sum (hij : P i j) (χ : Table I → ℝ) :
    (∑ B ∈ monomialTables P a t (d + Finsupp.single i 1), tableWeight B * χ B) =
      ∑ B ∈ monomialTables P a (extraColumn t j) d, tableWeight B * compensate i j χ B := by
  let U := monomialTables P a (extraColumn t j) d
  let V := monomialTables P a t (d + Finsupp.single i 1)
  have he : U.filter (fun b ↦ 0 < b i j) = V.image (raiseCell i j) := by
    ext B
    rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hu,hb⟩
      exact ⟨lowerCell i j B,(raise_mem_iff hij).mp ((raise_lower hb).symm ▸ hu), raise_lower hb⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨(raise_mem_iff hij).mpr hb, by simp [raiseCell]⟩
  have hinj : Function.Injective (raiseCell i j) :=
    Function.LeftInverse.injective (lower_raise i j)
  let f := fun B ↦ tableWeight B * compensate i j χ B
  have hf : ∑ B ∈ U, f B = ∑ B ∈ U.filter (fun b ↦ 0 < b i j), f B := by
    rw [sum_filter]
    apply sum_congr rfl
    intro B _
    split
    · rfl
    · next h =>
      have hb : B i j = 0 := by omega
      simp [f, compensate, hb]
  rw [hf,he,sum_image hinj.injOn]
  apply sum_congr rfl
  intro B _
  simp only [f, compensate, lower_raise]
  rw [← mul_assoc, show (raiseCell i j B i j : ℝ) = (B i j : ℝ) + 1 by simp [raiseCell],
    raise_weight]

end NHBandPoisson.RevisedOpen
