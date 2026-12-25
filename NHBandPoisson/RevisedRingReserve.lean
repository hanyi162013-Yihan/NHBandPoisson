module

public import NHBandPoisson.RevisedRingMultiplicity
public import NHBandPoisson.RevisedOpenFunctional

/-! Appendix B.2. Every owner contributes one reserved unit in a
prescribed receiver row. This restores the equal margins and multiplies
the table weight by the designated cell in each column. -/

@[expose] public noncomputable section

open Finset
open NHBandPoisson.RevisedOpen

namespace NHBandPoisson.RevisedRing

variable {I : Type*} [DecidableEq I] (r : I → I)

def reserve (b : Table I) (i j : I) := b i j + if r j = i then 1 else 0
def remove (B : Table I) (i j : I) := B i j - if r j = i then 1 else 0

theorem remove_reserve (b : Table I) : remove r (reserve r b) = b := by
  funext i j
  exact Nat.add_sub_cancel _ _

theorem reserve_remove {B : Table I} (hB : ∀ j, 0 < B (r j) j) : reserve r (remove r B) = B := by
  funext i j
  apply Nat.sub_add_cancel
  split
  · next he => subst i; exact hB j
  · exact Nat.zero_le _

variable [Fintype I] {P : I → I → Prop} [DecidableRel P] {a : I → ℕ}

theorem reserve_mem_iff (ha : ∀ i, 0<a i) (hr : ∀ j, P (r j) j) (b : Table I) :
    reserve r b ∈ canonicalSupportedTables a a P ↔
      b ∈ monomialTables P a (fun i ↦ a i-1) (rowDegree r) := by
  rw [mem_canonicalSupportedTables,mem_monomialTables]
  have hrow (i) : (∑ j, reserve r b i j) = (∑ j, b i j) + rowDegree r i := by
    simp [reserve,sum_add_distrib,rowDegree_apply,Fintype.card_subtype]
  have hcol (j) : (∑ i, reserve r b i j) = (∑ i, b i j)+1 := by
    simp [reserve,sum_add_distrib]
  simp_rw [hrow,hcol]
  apply and_congr_right'
  apply and_congr
  · apply forall_congr'
    intro j
    have := ha j
    omega
  · apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hij
    have h : r j ≠ i := fun h ↦ hij (h ▸ hr j)
    simp [reserve,h]

def designated (B : Table I) := ∏ j, (B (r j) j:ℝ)

theorem factorial_reserve (b : Table I) :
    (∏ p : I × I, ((reserve r b p.1 p.2).factorial : ℝ)) =
      (∏ p : I × I, ((b p.1 p.2).factorial : ℝ)) * designated r (reserve r b) := by
  have hcol (j : I) :
      (∏ i, ((reserve r b i j).factorial:ℝ)) =
        (∏ i, ((b i j).factorial:ℝ)) * (reserve r b (r j) j:ℝ) := by
    let f (i : I) := if r j=i then ((b i j:ℝ)+1) else 1
    have hf : (∏ i, f i) = (reserve r b (r j) j:ℝ) := by simp [f,reserve]
    rw [← hf,← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : r j=i
    · simp [f,reserve,h,Nat.factorial_succ,mul_comm]
    · simp [f,reserve,h]
  simp only [Fintype.prod_prod_type]
  rw [prod_comm (f:=fun i j ↦ ((reserve r b i j).factorial:ℝ)),
    prod_comm (f:=fun i j ↦ ((b i j).factorial:ℝ))]
  simp_rw [hcol,prod_mul_distrib]
  rfl

theorem weight_reserve (b : Table I) :
    tableWeight (reserve r b) * designated r (reserve r b) = tableWeight b := by
  have hp : 0 < designated r (reserve r b) :=
    prod_pos fun j _ ↦ by simp [reserve]; positivity
  rw [tableWeight,factorial_reserve,mul_inv_rev,mul_right_comm,inv_mul_cancel₀ hp.ne',one_mul]
  rfl

theorem mass_reserved (ha : ∀ i, 0<a i) (hr : ∀ j, P (r j) j) (χ : Table I → ℝ) :
    mass P a (fun i ↦ a i-1) χ (rowDegree r) =
      ∑ B ∈ canonicalSupportedTables a a P, tableWeight B * designated r B * χ (remove r B) := by
  unfold mass
  refine sum_of_injOn (reserve r) (Function.LeftInverse.injective
    (remove_reserve r)).injOn (fun b hb ↦ (reserve_mem_iff r ha hr b).mpr hb) ?_ ?_
  · intro B hB h
    have hn : ¬∀ j, 0 < B (r j) j := by
      intro hp
      have he := reserve_remove r hp
      exact h ⟨remove r B,(reserve_mem_iff r ha hr _).mp (by rw [he]; exact hB),he⟩
    push Not at hn
    obtain ⟨j,hj⟩ := hn
    have hd : designated r B = 0 := prod_eq_zero (mem_univ j) (by simp [Nat.eq_zero_of_le_zero hj])
    rw [hd,mul_zero,zero_mul]
  · intro b _
    rw [weight_reserve,remove_reserve]

end NHBandPoisson.RevisedRing
