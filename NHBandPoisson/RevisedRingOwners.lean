module

public import NHBandPoisson.RevisedRingHall
public import NHBandPoisson.RevisedRingRescale

/-! A nonzero combined coefficient determines one receiver for each
column and no more than three slots for any receiver. This also bounds
the price for changing any prescribed set of forced counts. -/

@[expose] public noncomputable section

open Matrix Finset
open scoped Fin.NatCast Fin.CommRing

namespace NHBandPoisson.RevisedRing

variable {W n : ℕ} [NeZero n] {d : Fin n →₀ ℕ}

def Assignable (d : Fin n →₀ ℕ) :=
  ∃ r : Fin n → Fin n, rowDegree r = d ∧ ∀ j, Adjacent (r j) j

theorem Assignable.le_three (ha : Assignable d) (i : Fin n) : d i ≤ 3 := by
  obtain ⟨r,rfl,hr⟩ := ha
  rw [rowDegree_apply,Fintype.card_subtype]
  have hsub : univ.filter (fun j ↦ r j = i) ⊆ slotNeighbors i := by
    intro j hj
    rw [mem_slotNeighbors, ← (mem_filter.mp hj).2]
    exact hr _
  refine (card_le_card hsub).trans ?_
  unfold slotNeighbors
  have h := card_insert_le (i-1) ({i+1} : Finset (Fin n))
  have h' := card_insert_le i ({i-1,i+1} : Finset (Fin n))
  rw [card_singleton] at h
  omega

theorem ambient_support (f : Profile W n) (a z : ℝ) (b u : Fin n)
    (hu : u ∉ ownedAxes b) (j : Fin (n+1)) :
    f.ambient a z b j u.succ = 0 := by
  simp only [ownedAxes,mem_insert,mem_singleton,not_or] at hu
  cases j using Fin.cases <;>
    simp [Profile.ambient,RevisedOpen.border,Profile.localMixed,delta,entry,hu.1,hu.2]

theorem ambient_assignable (f : Profile W n) (a z : Fin n → ℝ)
    (hd : (linearPencil (fun b ↦ restrictEdges (f.ambient (a b) (z b) b))).det.coeff d ≠ 0) :
    Assignable d := by
  let t₀ := (0:Fin n).succ
  let U := constraintShear t₀ (sumDirection n : Fin (n+1) → ℝ)
  let H (b i : Fin n) (e : Fin (n+1)) :=
    (U * f.ambient (a b) (z b) b) (t₀.succAbove i) e
  let R (e : Fin (n+1)) (j : Fin n) := U (t₀.succAbove j) e
  have he (b i j) : restrictEdges (f.ambient (a b) (z b) b) i j =
      ∑ e, H b i e * R e j := rfl
  obtain ⟨r,t,hr,ht,hsel⟩ := linearPencil_assignment he hd
  have hp (i) : t i = 0 ∨ ∃ e ∈ ownedAxes (r i), t i = e.succ := by
    cases heq : t i using Fin.cases with
    | zero => exact Or.inl rfl
    | succ u =>
      refine Or.inr ⟨u,?_,rfl⟩
      by_contra hu
      apply hsel i
      rw [heq]
      unfold H
      rw [Matrix.mul_apply]
      exact sum_eq_zero fun j _ ↦ by rw [ambient_support _ _ _ _ _ hu,mul_zero]
  obtain ⟨σ,hσ⟩ := slot_owners ht hp
  refine ⟨r ∘ σ.symm,?_,fun j ↦ by simpa using hσ (σ.symm j)⟩
  rw [← hr,rowDegree,rowDegree]
  exact Equiv.sum_comp σ.symm (fun i ↦ Finsupp.single (r i) 1)

variable {μ : Fin n → ℝ} {l l' : Fin n → ℕ} {z : ℂ}

theorem combined_assignable (hd : (combined W z μ l).coeff d ≠ 0) : Assignable d := by
  let f := unmasked W z μ l
  change (f.spectralPoly + f.markPoly).coeff d ≠ 0 at hd
  rw [← f.spectralPoly_eq (sq_nonneg _), ← f.markPoly_eq,
    AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hd
  by_cases h : (linearPencil f.spectralForms).det.coeff d = 0
  · rw [h,zero_add] at hd
    exact ambient_assignable f (fun _ ↦ 1) (fun _ ↦ 0) hd
  · exact ambient_assignable f f.b (fun _ ↦ Real.sqrt f.q) h

theorem combined_nonneg (hn : 1<n) (hm : ∀ b, 0<μ b) :
    0 ≤ (combined W z μ l).coeff d := by
  let f := unmasked W z μ l
  unfold combined
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact add_nonneg (Profile.spectralPoly_nonneg (f:=f) hn hm (sq_nonneg _) d)
    (Profile.markPoly_nonneg (f:=f) hn hm (sq_nonneg _) d)

theorem combined_cost (hn : 1<n) (hm : ∀ i, 0<μ i)
    (hl : ∀ i, l i<W) (hl' : ∀ i, l' i<W)
    (S : Finset (Fin n)) (he : ∀ i ∉ S, l' i = l i) (d : Fin n →₀ ℕ) :
    (combined W z μ l).coeff d ≤ (W:ℝ)^(3*S.card) * (combined W z μ l').coeff d := by
  by_cases hd : (combined W z μ l).coeff d = 0
  · rw [hd]
    exact mul_nonneg (by positivity) (combined_nonneg hn hm)
  have ha := combined_assignable hd
  have hw : 1 ≤ (W:ℝ) := by exact_mod_cast (Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (hl 0)))
  let C (i) : ℝ := if i ∈ S then W else 1
  have hc (i) : 1≤C i := by unfold C; split; exact hw; exact le_rfl
  have hr (i) : ((W-l' i:ℕ):ℝ) ≤ C i*((W-l i:ℕ):ℝ) := by
    unfold C
    split
    · exact (show ((W-l' i:ℕ):ℝ) ≤ W by exact_mod_cast Nat.sub_le _ _).trans
        (le_mul_of_one_le_right (by positivity) (by exact_mod_cast Nat.sub_pos_of_lt (hl i)))
    · next hi => rw [he i hi, one_mul]
  refine (combined_compare hn hm hl hl' hc hr d).trans (mul_le_mul_of_nonneg_right ?_
    (combined_nonneg hn hm))
  have hprod : (∏ i, C i ^ d i) = ∏ i ∈ S, (W:ℝ) ^ d i := by
    simp [C,ite_pow]
  rw [hprod,prod_pow_eq_pow_sum]
  apply pow_le_pow_right₀ hw
  exact (sum_le_sum (fun i (_ : i ∈ S) ↦ ha.le_three i)).trans_eq (by simp [mul_comm])

end NHBandPoisson.RevisedRing
