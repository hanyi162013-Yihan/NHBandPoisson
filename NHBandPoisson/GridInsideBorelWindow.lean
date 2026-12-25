module

public import NHBandPoisson.PlanarGridFrontierArea

/-! Intersecting the cells with a bounded Borel observation window
adds only the neighborhood of that window's frontier. -/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal

namespace NHBandPoisson

theorem iUnion_inter_planarGridCell_ae_eq {R : ℝ} (hR : 0≤R) {m : ℕ} (hm : 0<m)
    {B : Set ℂ} (hB : B⊆planarRectangle (-R) R (-R) R) :
    (⋃ i,B∩planarGridCell R m i)=ᵐ[(volume:Measure ℂ)] B := by
  have hB' : B=ᵐ[(volume:Measure ℂ)] B := EventuallyEq.rfl
  have he := EventuallyEqSet.inter hB' (iUnion_planarGridCell_ae_eq_square hR hm)
  rw [inter_eq_left.mpr hB,inter_iUnion] at he
  exact he

theorem volumeReal_windowFrontierUnion_inter_grid_le {R r : ℝ}
    (hR : 0≤R) (hr : 0≤r) {m : ℕ} (hm : 0<m) (hScale : (m:ℝ)*r≤1)
    {B : Set ℂ} (hB : B⊆planarRectangle (-R) R (-R) R) :
    volume.real (windowFrontierUnion r (fun i ↦ B∩planarGridCell R m i))≤
      volume.real (thickening r (frontier B))+16*(R+1)*((m:ℝ)*r) := by
  let U := thickening r (frontier B)
  let V := windowFrontierUnion r (planarGridCell R m)
  have hLoc (i : Fin m×Fin m) :
      thickening r (frontier (B∩planarGridCell R m i))⊆
      U ∪ thickening r (frontier (planarGridCell R m i)) := by
    change _⊆thickening r (frontier B) ∪ _
    rw [← thickening_union]
    exact thickening_subset_of_subset r ((frontier_inter_subset B (planarGridCell R m i)).trans
      (union_subset_union inter_subset_left inter_subset_right))
  have hInc : windowFrontierUnion r (fun i ↦ B∩planarGridCell R m i)⊆U∪V :=
    iUnion_subset fun i ↦ (hLoc i).trans (union_subset_union_right _ (subset_iUnion
      (fun j ↦ thickening r (frontier (planarGridCell R m j))) i))
  have hr₁ : r≤1 := (le_mul_of_one_le_left hr (show (1:ℝ)≤m by exact_mod_cast hm)).trans hScale
  have hUT : U⊆closedBall (0:ℂ) (2*R+1) :=
    frontier_thickening_subset_closedBall_add_one (hB.trans planarSquare_subset_closedBall) hr₁
  have hVT : V⊆closedBall (0:ℂ) (2*R+1) :=
    windowFrontierUnion_subset_closedBall_add_one hr₁ (planarGridCell_subset_closedBall hR hm)
  have hFin : volume (U∪V)≠∞ := ne_top_of_le_ne_top (isCompact_closedBall (0:ℂ) (2*R+1)).measure_lt_top.ne
    (measure_mono (union_subset hUT hVT))
  exact (measureReal_mono hInc hFin).trans ((measureReal_union_le U V).trans
    (add_le_add_right (volumeReal_gridFrontierUnion_le hR hr hm hScale) _))

end NHBandPoisson
