module

public import NHBandPoisson.GridInsideBorelWindow

/-! Intersecting every window with a common grid adds only one grid
frontier term to the union of the frontier neighborhoods. -/

@[expose] public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace NHBandPoisson

theorem volumeReal_windowFrontierUnion_family_inter_grid_le
    {I : Type*} {R r : ℝ} (hR : 0≤R) (hr : 0≤r)
    {m : ℕ} (hm : 0<m) (hScale : (m:ℝ)*r≤1)
    {U : I → Set ℂ} (hU : ∀ i, U i ⊆ planarRectangle (-R) R (-R) R) :
    volume.real (windowFrontierUnion r
      (fun a : I × (Fin m × Fin m) ↦ U a.1 ∩ planarGridCell R m a.2))≤
      volume.real (windowFrontierUnion r U)+16*(R+1)*((m:ℝ)*r) := by
  let A := windowFrontierUnion r U
  let B := windowFrontierUnion r (planarGridCell R m)
  have hInc :
      windowFrontierUnion r (fun a : I × (Fin m × Fin m) ↦ U a.1 ∩ planarGridCell R m a.2) ⊆ A ∪ B := by
    apply iUnion_subset
    intro a
    refine (thickening_subset_of_subset r ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right))).trans ?_
    rw [thickening_union]
    exact union_subset_union
      (subset_iUnion (fun i ↦ thickening r (frontier (U i))) a.1)
      (subset_iUnion (fun j ↦ thickening r (frontier (planarGridCell R m j))) a.2)
  have hr₁ : r≤1 := (le_mul_of_one_le_left hr (show (1:ℝ)≤m by exact_mod_cast hm)).trans hScale
  have hAC : A⊆closedBall (0:ℂ) (2*R+1) :=
    windowFrontierUnion_subset_closedBall_add_one hr₁ (fun i ↦ (hU i).trans planarSquare_subset_closedBall)
  have hBC : B⊆closedBall (0:ℂ) (2*R+1) :=
    windowFrontierUnion_subset_closedBall_add_one hr₁ (planarGridCell_subset_closedBall hR hm)
  have hFin : volume (A∪B)≠∞ := ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) (2*R+1)).measure_lt_top.ne
    (measure_mono (union_subset hAC hBC))
  exact (measureReal_mono hInc hFin).trans ((measureReal_union_le A B).trans
    (add_le_add le_rfl (volumeReal_gridFrontierUnion_le hR hr hm hScale)))

end NHBandPoisson
