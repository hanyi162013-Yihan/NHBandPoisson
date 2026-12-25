module

public import NHBandPoisson.AllocationTableSum

/-! Diagonal unit-variance row moments count supported transverse
bijections, with exact multiplicity for each feasible table. -/

@[expose] public section

open scoped BigOperators Matrix

namespace NHBandPoisson

variable {R C L M : Type*}
variable [Fintype R] [Fintype C] [Fintype L] [Fintype M]
variable [DecidableEq R] [DecidableEq C] [DecidableEq L] [DecidableEq M]

theorem determinantMoment_supportedTransverse (f : R ≃ C) (r : R → L) (c : C → M)
    (P : L → M → Prop) [DecidableRel P] :
    determinantMoment (fun x ↦ Matrix.diagonal (fun j ↦ if P (r x) (c (f j)) then (1 : ℂ) else 0)) =
      ∑ B ∈ (allocationTables r c).filter (fun B ↦ ∀ l j, ¬P l j → B l j=0),
        allocationTableMultiplicity r c B := by
  classical
  let e : (R ≃ R) ≃ (R ≃ C) := Equiv.equivCongr (Equiv.refl R) f
  let h (g : R ≃ C) : ℂ := if ∀ x, P (r x) (c (g x)) then 1 else 0
  rw [determinantMoment_diagonalRows]
  have hp (σ : Equiv.Perm R) :
      (∏ x, if P (r x) (c (f (σ x))) then (1 : ℂ) else 0) = h (e σ) := by
    change (∏ x, if P (r x) (c (f (σ x))) then (1 : ℂ) else 0) =
      if ∀ x, P (r x) (c (f (σ x))) then 1 else 0
    by_cases hb : ∀ x, P (r x) (c (f (σ x)))
    · simp [hb]
    · rw [ite_eq_right hb]
      simp only [not_forall] at hb
      obtain ⟨x,hx⟩ := hb
      exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)
  simp_rw [hp]
  rw [Equiv.sum_comp e h]
  let weight (B : L → M → ℕ) : ℂ := if ∀ l j, ¬P l j → B l j=0 then 1 else 0
  have hw (g : R ≃ C) : h g = weight (allocationTableOfEquiv r c g) := by
    unfold h weight
    simp only [allocationTableOfEquiv_support_iff r c g P]
  simp_rw [hw]
  rw [sum_equiv_groupByAllocationTable,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro B _
  unfold weight
  split_ifs <;> simp

end NHBandPoisson
