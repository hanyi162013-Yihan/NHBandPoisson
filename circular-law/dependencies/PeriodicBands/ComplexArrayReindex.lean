module

public import PeriodicBands.OriginalArrayReindex

public import PeriodicBands.OriginalCoordinateSelection

/-! # Reindexing both axes preserves the actual original entry-array law -/

@[expose] public section
noncomputable section
open EllipticLaw.Section4
open MeasureTheory
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem complex_array_submatrix_measurePreserving {ι κ ν ξ : Type*}
    [Fintype ι] [Fintype κ] [Fintype ν] [Fintype ξ]
    (laws : ι → κ → CenteredUnitLaw) (r : ν ↪ ι) (c : ξ ↪ κ) :
    MeasurePreserving (fun x : ι → κ → ℂ => fun i : ν => fun j : ξ => x (r i) (c j))
      (Measure.pi (fun i => Measure.pi (fun j => (laws i j).law)))
      (Measure.pi (fun i => Measure.pi (fun j => (laws (r i) (c j)).law))) := by
  have hRows := independent_coordinate_restriction_measurePreserving
    (fun i : ι => Measure.pi (fun j : κ => (laws i j).law)) r r.injective
  have hCols := measurePreserving_pi
    (fun i : ν => Measure.pi (fun j : κ => (laws (r i) j).law))
    (fun i : ν => Measure.pi (fun j : ξ => (laws (r i) (c j)).law))
    (fun i => independent_coordinate_restriction_measurePreserving
      (fun j : κ => (laws (r i) j).law) c c.injective)
  exact hCols.comp hRows

end PeriodicBands
