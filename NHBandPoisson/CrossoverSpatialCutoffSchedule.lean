module

public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Data.Finset.Max

/-! A slowly increasing choice of cutoff index preserves eventual
estimates already established separately at each fixed cutoff. -/

@[expose] public noncomputable section

open Filter

namespace NHBandPoisson

theorem exists_crossoverSpatialCutoffSchedule (P : ℕ → ℕ → Prop)
    (h : ∀ j, ∀ᶠ n in atTop, P j n) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ n in atTop, P (j n) n := by
  classical
  choose N hN using fun j ↦ eventually_atTop.mp (h j)
  let S (n : ℕ) := insert 0 ((Finset.range (n+1)).filter fun j ↦ N j ≤ n)
  have hS (n : ℕ) : (S n).Nonempty := Finset.insert_nonempty _ _
  let j (n : ℕ) := (S n).max' (hS n)
  have hJ : Tendsto j atTop atTop := by
    refine tendsto_atTop.mpr fun m ↦ ?_
    filter_upwards [eventually_ge_atTop (max m (N m))] with n hn
    have h₁ : m < n+1 := Nat.lt_succ_of_le ((le_max_left _ _).trans hn)
    have h₂ : N m ≤ n := (le_max_right _ _).trans hn
    exact Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₁,h₂⟩))
  refine ⟨j,hJ,?_⟩
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  have hj : j n ∈ S n := Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hj with hj0 | hjn
  · rw [hj0]
    exact hN 0 n hn
  · exact hN _ n (Finset.mem_filter.mp hjn).2

end NHBandPoisson
