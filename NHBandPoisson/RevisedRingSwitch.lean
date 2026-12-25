module

public import NHBandPoisson.CanonicalAllocationTables

/-! Appendix C.4. Translate one endpoint of a monomial by transferring one
unit between two transverse rows in a common column. The margin convention
retains the endpoint in the total row demand. -/

@[expose] public noncomputable section

open Finset

namespace NHBandPoisson.RevisedRing

variable {I : Type*} [Fintype I] [DecidableEq I]

def markedTables (P : I → I → Prop) [DecidableRel P] (a t : I → ℕ) (e : I) :
    Finset (I → I → ℕ) :=
  if 0 < a e then canonicalSupportedTables (fun i ↦ a i - if i=e then 1 else 0) t P else ∅

theorem mem_markedTables {P : I → I → Prop} [DecidableRel P] {a t : I → ℕ}
    {e : I} {B : I → I → ℕ} :
    B ∈ markedTables P a t e ↔
    (∀ i, (∑ j, B i j) + (if i=e then 1 else 0) = a i) ∧
    (∀ j, ∑ i, B i j = t j) ∧ (∀ i j, ¬P i j → B i j = 0) := by
  unfold markedTables
  split
  · rw [mem_canonicalSupportedTables]
    apply and_congr_left'
    apply forall_congr'
    intro i
    by_cases hi : i = e
    · subst i
      rw [ite_eq_left rfl]
      omega
    · simp [hi]
  · simp only [notMem_empty, false_iff]
    rintro ⟨h, -⟩
    specialize h e
    rw [ite_eq_left rfl] at h
    omega

/-- Factor depending on the transverse table in (C.5). -/
def tableWeight (B : I → I → ℕ) : ℝ := (∏ p : I × I, ((B p.1 p.2).factorial : ℝ))⁻¹

omit [DecidableEq I] in
theorem tableWeight_pos (B : I → I → ℕ) : 0 < tableWeight B :=
  inv_pos.mpr (prod_pos fun _ _ ↦ by positivity)

omit [DecidableEq I] in
theorem tableFactorialWeight_eq (a t : I → ℕ) (B : I → I → ℕ) :
    tableFactorialWeight a t B =
      ((∏ i, ((a i).factorial : ℝ)) * ∏ j, ((t j).factorial : ℝ)) * tableWeight B :=
  div_eq_mul_inv _ _

def switch (i j : I) (B : I → I → ℕ) (u v : I) : ℕ :=
  B u v + (if u=i ∧ v=i then 1 else 0) - (if u=j ∧ v=i then 1 else 0)

omit [Fintype I] in
theorem switch_add {i j : I} {B : I → I → ℕ} (hb : 0 < B j i) (u v : I) :
    switch i j B u v + (if u=j ∧ v=i then 1 else 0) =
      B u v + (if u=i ∧ v=i then 1 else 0) := by
  apply Nat.sub_add_cancel
  split
  · obtain ⟨rfl,rfl⟩ := ‹_ ∧ _›
    omega
  · exact Nat.zero_le _

omit [Fintype I] in
theorem switch_injective {i j : I} {B D : I → I → ℕ} (hb : 0 < B j i) (hd : 0 < D j i)
    (he : switch i j B = switch i j D) : B = D := by
  funext u v
  have h := switch_add hb u v
  rw [he, switch_add hd] at h
  exact (Nat.add_right_cancel h).symm

theorem switch_mem_markedTables {P : I → I → Prop} [DecidableRel P] {a t : I → ℕ}
    {i j : I} {B : I → I → ℕ} (hi : P i i) (hj : P j i)
    (hB : B ∈ markedTables P a t i) (hb : 0 < B j i) :
    switch i j B ∈ markedTables P a t j := by
  obtain ⟨hr,hc,hs⟩ := mem_markedTables.mp hB
  refine mem_markedTables.mpr ⟨fun u ↦ ?_,fun v ↦ ?_,fun u v h ↦ ?_⟩
  · have he := sum_congr (rfl : univ = univ) (fun v _ ↦ switch_add hb u v)
    rw [sum_add_distrib, sum_add_distrib] at he
    have hx (k : I) : (∑ v : I, if u=k ∧ v=i then 1 else 0 : ℕ) = if u=k then 1 else 0 := by
      by_cases h : u=k <;> simp [h]
    rw [hx, hx, hr] at he
    exact he
  · have he := sum_congr (rfl : univ = univ) (fun u _ ↦ switch_add hb u v)
    rw [sum_add_distrib, sum_add_distrib, hc] at he
    by_cases hv : v=i <;> simpa [hv] using he
  · have h₁ : ¬(u=i ∧ v=i) := by rintro ⟨rfl,rfl⟩; contradiction
    have h₂ : ¬(u=j ∧ v=i) := by rintro ⟨rfl,rfl⟩; contradiction
    simp [switch, hs u v h, h₁, h₂]

/-- The exact factorial ratio, including the boundary case with one available unit. -/
theorem tableWeight_switch {i j : I} {B : I → I → ℕ} (hij : i ≠ j) (hb : 0 < B j i) :
    tableWeight (switch i j B) * ((B i i : ℝ) + 1) = tableWeight B * (B j i : ℝ) := by
  let F (D : I → I → ℕ) (p : I × I) := ((D p.1 p.2).factorial : ℝ)
  have h (p : I × I) :
      F (switch i j B) p * (if p = (j,i) then (B j i:ℝ) else 1) =
        F B p * (if p = (i,i) then (B i i:ℝ)+1 else 1) := by
    obtain ⟨u,v⟩ := p
    by_cases h₁ : u = i ∧ v = i
    · obtain ⟨rfl,rfl⟩ := h₁
      simp [switch, F, hij, Nat.factorial_succ, mul_comm]
    by_cases h₂ : u = j ∧ v = i
    · obtain ⟨rfl,rfl⟩ := h₂
      have hs : (B u v - 1).factorial * B u v = (B u v).factorial := by
        rw [mul_comm, Nat.mul_factorial_pred hb.ne']
      simpa [F, switch, hij.symm] using congrArg (Nat.cast : ℕ → ℝ) hs
    simp [F, switch, h₁, h₂]
  have he := prod_congr (rfl : univ = univ) (fun p _ ↦ h p)
  rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq', ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _)] at he
  have hp (D : I → I → ℕ) : 0 < ∏ p, F D p := prod_pos fun _ _ ↦ by unfold F; positivity
  change (∏ p, F (switch i j B) p)⁻¹ * _ = (∏ p, F B p)⁻¹ * _
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff (hp _).ne' (hp _).ne']
  exact (mul_comm _ _).trans (he.symm.trans (mul_comm _ _))

end NHBandPoisson.RevisedRing
