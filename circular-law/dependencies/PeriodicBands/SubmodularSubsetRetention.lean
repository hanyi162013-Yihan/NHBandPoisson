module

public import PeriodicBands.FiniteDiminishingReturns
public import Mathlib.Data.Finset.Max

/-! # A deterministic subset retains its proportion of a submodular value

Repeatedly delete a point with minimal value loss. This replaces the
uniform-ordering expectation argument by a finite deterministic induction.
-/

@[expose] public section
noncomputable section
open scoped BigOperators
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem diminishing_returns_exists_good_deletion {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (h : FiniteDiminishingReturns f) (hEmpty : f ∅ = 0)
    (S : Finset α) (hS : S.Nonempty) :
    ∃ i ∈ S, ((S.card : ℝ) - 1) * f S ≤ (S.card : ℝ) * f (S.erase i) := by
  obtain ⟨i, hi, hMax⟩ := S.exists_max_image (fun i => f (S.erase i)) hS
  refine ⟨i, hi, ?_⟩
  apply (diminishing_returns_sum_remaining_values h hEmpty S).trans
  have hSum := Finset.sum_le_sum (fun j hj => hMax j hj)
  simpa only [Finset.sum_const, nsmul_eq_mul] using hSum

theorem diminishing_returns_subset_retention {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (h : FiniteDiminishingReturns f) (hEmpty : f ∅ = 0)
    (S : Finset α) : ∀ k : ℕ, k ≤ S.card →
      ∃ I : Finset α, I ⊆ S ∧ I.card = k ∧ (k : ℝ) * f S ≤ (S.card : ℝ) * f I := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  intro k hk
  by_cases hk0 : k = 0
  · subst k
    exact ⟨∅, Finset.empty_subset _, by simp, by simp [hEmpty]⟩
  by_cases hkEq : k = S.card
  · exact ⟨S, Finset.Subset.refl _, hkEq.symm, by rw [hkEq]⟩
  have hkPos : 0 < k := Nat.pos_of_ne_zero hk0
  have hkLt : k < S.card := lt_of_le_of_ne hk hkEq
  have hS : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hkPos hk)
  obtain ⟨i, hi, hDelete⟩ := diminishing_returns_exists_good_deletion h hEmpty S hS
  have hCard : (S.erase i).card + 1 = S.card := Finset.card_erase_add_one hi
  have hkErase : k ≤ (S.erase i).card := by omega
  obtain ⟨I, hIS, hIk, hRetain⟩ := ih (S.erase i) (Finset.erase_ssubset hi) k hkErase
  refine ⟨I, hIS.trans (Finset.erase_subset _ _), hIk, ?_⟩
  have hCardReal : ((S.erase i).card : ℝ) + 1 = S.card := by exact_mod_cast hCard
  have hErasePos : (0 : ℝ) < (S.erase i).card := by exact_mod_cast lt_of_lt_of_le hkPos hkErase
  have hEraseCardReal : ((S.erase i).card : ℝ) = (S.card : ℝ) - 1 := by linarith
  have hDelete' : ((S.erase i).card : ℝ) * f S ≤ (S.card : ℝ) * f (S.erase i) := by
    rw [hEraseCardReal]
    exact hDelete
  have hCombined : ((S.erase i).card : ℝ) * ((k : ℝ) * f S) ≤
      ((S.erase i).card : ℝ) * ((S.card : ℝ) * f I) := by
    calc
      _ = (k : ℝ) * (((S.erase i).card : ℝ) * f S) := by ring
      _ ≤ (k : ℝ) * ((S.card : ℝ) * f (S.erase i)) :=
        mul_le_mul_of_nonneg_left hDelete' (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      _ = (S.card : ℝ) * ((k : ℝ) * f (S.erase i)) := by ring
      _ ≤ (S.card : ℝ) * (((S.erase i).card : ℝ) * f I) :=
        mul_le_mul_of_nonneg_left hRetain (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)
      _ = _ := by ring
  exact (mul_le_mul_iff_of_pos_left hErasePos).mp hCombined

end PeriodicBands
