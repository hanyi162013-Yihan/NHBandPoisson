module

public import PeriodicBands.GreedyProjectionGeometry

/-! # Projection updates that also handle an exactly dependent row -/

@[expose] public section
noncomputable section
open ContinuousLinearMap
open scoped Classical
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem greedyProjectionUpdate_eq_self_of_residual_zero (Q : E →L[ℂ] E) (x : E)
    (hx : greedyProjectionResidual Q x = 0) : greedyProjectionUpdate Q x = Q := by
  have hu : greedyProjectionUnitResidual Q x = 0 := by simp [greedyProjectionUnitResidual, hx]
  ext y
  simp [greedyProjectionUpdate, hu]

theorem chronological_projection_update_is_projection (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) (x : E) :
    IsStarProjection (greedyProjectionUpdate Q x) := by
  by_cases hx : greedyProjectionResidual Q x = 0
  · rw [greedyProjectionUpdate_eq_self_of_residual_zero Q x hx]
    exact hQ
  · exact greedyProjectionUpdate_is_projection Q hQ x hx

theorem chronological_projection_update_fixes_row (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) (x : E) :
    greedyProjectionUpdate Q x x = x := by
  by_cases hx : greedyProjectionResidual Q x = 0
  · rw [greedyProjectionUpdate_eq_self_of_residual_zero Q x hx]
    exact (sub_eq_zero.mp hx).symm
  · exact greedyProjectionUpdate_fixes_row Q hQ x hx

theorem chronological_projection_update_trace [FiniteDimensional ℂ E] (Q : E →L[ℂ] E) (x : E) :
    (greedyProjectionUpdate Q x).toLinearMap.trace ℂ E = Q.toLinearMap.trace ℂ E +
      if greedyProjectionResidual Q x = 0 then 0 else 1 := by
  by_cases hx : greedyProjectionResidual Q x = 0
  · rw [greedyProjectionUpdate_eq_self_of_residual_zero Q x hx, if_pos hx, add_zero]
  · rw [if_neg hx]
    exact greedyProjectionUpdate_trace Q x hx

theorem chronological_projection_update_finrank_le [FiniteDimensional ℂ E]
    (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) (x : E) :
    Module.finrank ℂ (greedyProjectionUpdate Q x).range ≤ Module.finrank ℂ Q.range + 1 := by
  have h := chronological_projection_update_trace Q x
  rw [starProjection_trace_eq_range_finrank _ (chronological_projection_update_is_projection Q hQ x),
    starProjection_trace_eq_range_finrank Q hQ] at h
  split_ifs at h
  · have hNat : Module.finrank ℂ (greedyProjectionUpdate Q x).range = Module.finrank ℂ Q.range := by
      rw [add_zero] at h
      exact_mod_cast h
    omega
  · have hNat : Module.finrank ℂ (greedyProjectionUpdate Q x).range = Module.finrank ℂ Q.range + 1 := by
      exact_mod_cast h
    omega

theorem starProjection_complement_finrank [FiniteDimensional ℂ E] (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) :
    Module.finrank ℂ (1 - Q).range = Module.finrank ℂ E - Module.finrank ℂ Q.range := by
  have h := starProjection_trace_eq_range_finrank (1 - Q) hQ.one_sub
  change (LinearMap.trace ℂ E) (1 - Q.toLinearMap) = _ at h
  rw [map_sub, LinearMap.trace_one, starProjection_trace_eq_range_finrank Q hQ,
    ← Nat.cast_sub (Submodule.finrank_le Q.range)] at h
  exact_mod_cast h.symm

end PeriodicBands
