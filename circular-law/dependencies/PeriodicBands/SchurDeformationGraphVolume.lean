module

public import PeriodicBands.RectangularCrossProductGraphAny
public import PeriodicBands.RectangularCrossProductGraph
public import PeriodicBands.InverseGraphVolume

/-! # The principal-square Schur deformation has an additive graph-volume budget -/

@[expose] public section
noncomputable section
open Matrix
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

theorem schur_deformation_graph_volume_bound {w m : ℕ} (hWM : w ≤ m)
    (A : Matrix (Fin w) (Fin w) ℂ) (B : Matrix (Fin w) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin w) ℂ) (E : Matrix (Fin m) (Fin m) ℂ) (hE : IsUnit E) :
    graphLogVolume (A - B * E⁻¹ * C) ≤ graphLogVolume A + rectangularGraphLogVolume B +
      rectangularGraphLogVolume C + graphLogVolume E - Real.log ‖E.det‖ + (w : ℝ) * Real.log 2 := by
  have hFirst := rectangular_graph_volume_square_right_mul hWM B E⁻¹
  have hProduct := rectangular_cross_product_graph_le_any (B * E⁻¹) C
  have hAdd := graphLogVolume_sub_le A (B * E⁻¹ * C)
  rw [inverse_graphLogVolume_identity E hE] at hFirst
  linarith

theorem schur_deformation_graph_volume_negative_log_bound {w m : ℕ} (hWM : w ≤ m)
    (A : Matrix (Fin w) (Fin w) ℂ) (B : Matrix (Fin w) (Fin m) ℂ)
    (C : Matrix (Fin m) (Fin w) ℂ) (E : Matrix (Fin m) (Fin m) ℂ) (hE : IsUnit E) :
    graphLogVolume (A - B * E⁻¹ * C) ≤ graphLogVolume A + rectangularGraphLogVolume B +
      rectangularGraphLogVolume C + graphLogVolume E + max 0 (-Real.log ‖E.det‖) + (w : ℝ) * Real.log 2 := by
  have h := schur_deformation_graph_volume_bound hWM A B C E hE
  linarith [le_max_right 0 (-Real.log ‖E.det‖)]

end PeriodicBands
