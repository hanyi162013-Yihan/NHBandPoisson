module

public import NHBandPoisson.PoissonWindowCountLimit
public import NHBandPoisson.FinitePointCellMatching

/-! Matching finite labeled configurations in cells with equal
occupancies. -/

@[expose] public section

open Set

namespace NHBandPoisson

universe u

theorem finitePointWindowCount_le_card {J : Type*} [Fintype J] (x : J → ℂ) (B : Set ℂ) :
    finitePointWindowCount x B ≤ Fintype.card J := by
  classical
  rw [finitePointWindowCount,← Finset.card_univ]
  exact Finset.card_filter_le _ _

/-- Equal counts in disjoint cells give a bijection of the point
labels which matches each pair in a common cell. -/
theorem exists_equiv_of_equal_cell_counts {I : Type*} {J K : Type u} [Fintype J] [Fintype K]
    (x : J → ℂ) (y : K → ℂ) {B : I → Set ℂ}
    (hDis : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hx : ∀ j, ∃ i, x j ∈ B i) (hy : ∀ k, ∃ i, y k ∈ B i)
    (hCount : ∀ i, finitePointWindowCount x (B i) = finitePointWindowCount y (B i)) :
    ∃ e : J ≃ K, ∀ j, ∃ i, x j ∈ B i ∧ y (e j) ∈ B i := by
  classical
  apply exists_equiv_of_equal_cell_card x y hDis hx hy
  intro i
  simpa only [Fintype.card_subtype,finitePointWindowCount] using hCount i

end NHBandPoisson
