module

public import NHBandPoisson.GridInsideBorelWindow
public import NHBandPoisson.BulkBorelWindowObservableLimit
public import NHBandPoisson.WindowStateCellCoverage

/-! The restricted square grid in a disk has disjoint cells, covers
up to an area-null set, and controls the displacement within a cell. -/

@[expose] public section

open MeasureTheory Metric Set Filter

namespace NHBandPoisson

noncomputable def gridCellIndex (m : ℕ) : Fin (m*m) ≃ Fin m × Fin m :=
  (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin m × Fin m) = m*m)).symm

def diskGridCell (k m : ℕ) (i : Fin (m*m)) : Set ℂ :=
  ball (0:ℂ) (k:ℝ) ∩ planarGridCell (k:ℝ) m (gridCellIndex m i)

theorem measurableSet_diskGridCell (k m : ℕ) (i : Fin (m*m)) :
    MeasurableSet (diskGridCell k m i) :=
  measurableSet_ball.inter (measurableSet_planarGridCell _ _ _)

theorem diskGridCell_subset_ball (k m : ℕ) (i : Fin (m*m)) :
    diskGridCell k m i ⊆ ball (0:ℂ) (k:ℝ) := inter_subset_left

theorem pairwise_disjoint_diskGridCell (k m : ℕ) :
    Pairwise fun i j ↦ Disjoint (diskGridCell k m i) (diskGridCell k m j) := by
  intro i j hij
  exact (pairwise_disjoint_planarGridCell (Nat.cast_nonneg k) m ((gridCellIndex m).injective.ne hij)).mono
    inter_subset_right inter_subset_right

theorem iUnion_diskGridCell_ae_eq_ball (k : ℕ) {m : ℕ} (hm : 0<m) :
    (⋃ i,diskGridCell k m i) =ᵐ[(volume:Measure ℂ)] ball (0:ℂ) (k:ℝ) := by
  have he : (⋃ i,diskGridCell k m i) =
      ⋃ i,ball (0:ℂ) (k:ℝ) ∩ planarGridCell (k:ℝ) m i :=
    (gridCellIndex m).surjective.iUnion_comp (fun i ↦ ball (0:ℂ) (k:ℝ) ∩ planarGridCell (k:ℝ) m i)
  rw [he]
  exact iUnion_inter_planarGridCell_ae_eq (Nat.cast_nonneg k) hm (ball_subset_planarSquare _)

theorem norm_sub_le_of_mem_diskGridCell {k m : ℕ} {i : Fin (m*m)} {x y : ℂ}
    (hx : x∈diskGridCell k m i) (hy : y∈diskGridCell k m i) : ‖x-y‖≤4*(k:ℝ)/(m:ℝ) := by
  let a := planarGridCenter (k:ℝ) m (gridCellIndex m i)
  calc
    ‖x-y‖ = ‖(x-a)-(y-a)‖ := by congr 1; ring
    _ ≤ ‖x-a‖+‖y-a‖ := norm_sub_le _ _
    _ ≤ 2*(k:ℝ)/(m:ℝ)+2*(k:ℝ)/(m:ℝ) :=
      add_le_add (norm_sub_planarGridCenter_le hx.2) (norm_sub_planarGridCenter_le hy.2)
    _ = _ := by ring

namespace PlanarPoissonSample

open FinitePlanarPoisson PlanarVagueMeasure

noncomputable def diskGridCount (k m : ℕ) (q : PlanarPoissonSample.State) : Fin (m*m) → ℕ :=
  borelWindowCountVector (diskGridCell k m)
    (FinitePlanarPoisson.configuration (boundedWindowState k (ball (0:ℂ) (k:ℝ)) q))

theorem measurable_diskGridCount (k m : ℕ) : Measurable (diskGridCount k m) :=
  (PlanarVagueMeasure.measurable_borelWindowCountVector (measurableSet_diskGridCell k m)
    (fun i ↦ isBounded_ball.subset (diskGridCell_subset_ball k m i))).comp
    (FinitePlanarPoisson.continuous_configuration.measurable.comp (measurable_boundedWindowState k measurableSet_ball))

theorem map_law_diskGridCount (k m : ℕ) :
    law.map (diskGridCount k m) = borelWindowCountVectorLaw (diskGridCell k m) := by
  have hC := PlanarVagueMeasure.measurable_borelWindowCountVector (measurableSet_diskGridCell k m)
    (fun i ↦ isBounded_ball.subset (diskGridCell_subset_ball k m i))
  change law.map (borelWindowCountVector (diskGridCell k m) ∘
    FinitePlanarPoisson.configuration ∘ boundedWindowState k (ball (0:ℂ) (k:ℝ))) = _
  rw [← Measure.map_map hC (FinitePlanarPoisson.continuous_configuration.measurable.comp
    (measurable_boundedWindowState k measurableSet_ball)),
    map_law_configuration_boundedWindowState k measurableSet_ball Subset.rfl isBounded_ball]
  exact map_windowLaw_borelWindowCountVector (measurableSet_diskGridCell k m)
    measurableSet_ball isBounded_ball (diskGridCell_subset_ball k m)

end PlanarPoissonSample

end NHBandPoisson
