module

public import PeriodicBands.ChronologicalProjectionUpdate

/-! # Normalized chronological residuals, including the zero branch -/

@[expose] public section
noncomputable section
open ContinuousLinearMap
open scoped ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem chronological_projection_update_fixes_unit (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) (x : E) :
    greedyProjectionUpdate Q x (greedyProjectionUnitResidual Q x) = greedyProjectionUnitResidual Q x := by
  by_cases hx : greedyProjectionResidual Q x = 0
  · have hu : greedyProjectionUnitResidual Q x = 0 := by simp [greedyProjectionUnitResidual, hx]
    rw [hu, map_zero]
  · exact greedyProjectionUpdate_fixes_unit Q hQ x hx

theorem chronological_unit_inner_row (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) (x : E) :
    ⟪greedyProjectionUnitResidual Q x, x⟫ = ((‖greedyProjectionResidual Q x‖ : ℝ) : ℂ) := by
  by_cases hx : greedyProjectionResidual Q x = 0
  · have hu : greedyProjectionUnitResidual Q x = 0 := by simp [greedyProjectionUnitResidual, hx]
    rw [hu, hx, norm_zero, Complex.ofReal_zero, inner_zero_left]
  · exact greedyProjectionUnitResidual_diagonal Q hQ x hx

end PeriodicBands
