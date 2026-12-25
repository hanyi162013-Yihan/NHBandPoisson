module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

/-! # Finite diminishing returns and the sum of deletion losses

This deterministic combinatorial core is independent of any matrix or
probabilistic premise. The graph-volume instantiation is a separate step.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

def FiniteDiminishingReturns {α : Type*} [DecidableEq α] (f : Finset α → ℝ) : Prop :=
  ∀ S T, S ⊆ T → ∀ i, i ∉ T → f (insert i T) - f T ≤ f (insert i S) - f S

theorem diminishing_returns_sum_deletion_losses {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (h : FiniteDiminishingReturns f) (S : Finset α) :
    (∑ i ∈ S, (f S - f (S.erase i))) ≤ f S - f ∅ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hEach (i : α) (hi : i ∈ S) :
        f (insert a S) - f ((insert a S).erase i) ≤ f S - f (S.erase i) := by
      have hSub : S.erase i ⊆ (insert a S).erase i :=
        Finset.erase_subset_erase i (Finset.subset_insert a S)
      have hd := h (S.erase i) ((insert a S).erase i) hSub i (Finset.notMem_erase i _)
      rw [Finset.insert_erase (Finset.mem_insert_of_mem hi), Finset.insert_erase hi] at hd
      exact hd
    have hSum := Finset.sum_le_sum (fun i hi => hEach i hi)
    linarith

theorem diminishing_returns_sum_remaining_values {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (h : FiniteDiminishingReturns f) (hEmpty : f ∅ = 0) (S : Finset α) :
    ((S.card : ℝ) - 1) * f S ≤ ∑ i ∈ S, f (S.erase i) := by
  have hLoss := diminishing_returns_sum_deletion_losses h S
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hEmpty] at hLoss
  linarith

end PeriodicBands
