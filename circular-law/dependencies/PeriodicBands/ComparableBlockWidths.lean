module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic

/-! # Uniform size thresholds for comparable dense blocks -/

@[expose] public section
open Filter
namespace PeriodicBands

theorem comparable_block_width_eventually (A N : ℕ) (hA : 0 < A) :
    ∀ᶠ M : ℕ in atTop, ∀ w : ℕ, M ≤ A * w → N ≤ w ∧ M ≤ w ^ 2 := by
  filter_upwards [eventually_ge_atTop (A * max N A)] with M hM
  intro w hAspect
  have hLarge : max N A ≤ w := by
    by_contra hNot
    have hlt : w < max N A := Nat.lt_of_not_ge hNot
    have hMul := Nat.mul_lt_mul_of_pos_left hlt hA
    omega
  refine ⟨(le_max_left _ _).trans hLarge, ?_⟩
  have hAW : A ≤ w := (le_max_right _ _).trans hLarge
  calc
    M ≤ A * w := hAspect
    _ ≤ w * w := Nat.mul_le_mul_right w hAW
    _ = w ^ 2 := by ring

end PeriodicBands
