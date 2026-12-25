module

public import Mathlib.Topology.Order.MonotoneConvergence

/-! Membership in a set is eventually constant along a convergent
sequence when its limit avoids the boundary. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace NHBandPoisson

theorem eventually_mem_iff_of_tendsto_of_notMem_frontier {X : Type*} [TopologicalSpace X]
    {F : ℕ → X} {x : X} (hF : Tendsto F atTop (𝓝 x)) {S : Set X} (hx : x ∉ frontier S) :
    ∀ᶠ n in atTop, F n ∈ S ↔ x ∈ S := by
  have hx' : x ∈ (frontier S)ᶜ := hx
  rw [compl_frontier_eq_union_interior] at hx'
  rcases hx' with h | h
  · filter_upwards [hF.eventually (mem_interior_iff_mem_nhds.mp h)] with n hn
    exact iff_of_true hn (interior_subset h)
  · filter_upwards [hF.eventually (mem_interior_iff_mem_nhds.mp h)] with n hn
    exact iff_of_false hn (interior_subset h)

end NHBandPoisson
