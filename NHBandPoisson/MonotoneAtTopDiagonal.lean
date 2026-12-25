module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! A common monotone index can follow the eventually valid stages of
a countable family of asymptotic estimates. -/

public section

open Filter

namespace NHBandPoisson

theorem exists_monotone_atTop_diagonal {P : ℕ → ℕ → Prop}
    (hP : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ d : ℕ → ℕ, Monotone d ∧ Tendsto d atTop atTop ∧ ∀ᶠ n in atTop, P (d n) n := by
  classical
  choose b hb using fun k ↦ eventually_atTop.mp (hP k)
  let d n := Nat.findGreatest (fun k ↦ b k ≤ n) n
  refine ⟨d, fun m n hmn ↦ Nat.findGreatest_mono (fun k hk ↦ hk.trans hmn) hmn, ?_, ?_⟩
  · apply Filter.tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop (max k (b k))] with n hn
    exact Nat.le_findGreatest ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn)
  · filter_upwards [eventually_ge_atTop (b 0)] with n hn
    exact hb (d n) n (Nat.findGreatest_spec (P := fun k ↦ b k ≤ n) (m := 0) (Nat.zero_le n) hn)

end NHBandPoisson
