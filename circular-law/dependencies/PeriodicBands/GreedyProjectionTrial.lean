module

public import PeriodicBands.GreedyProjectionTrace

/-! # An accepted/rejected greedy row trial preserves the projection invariant -/

@[expose] public section
noncomputable section
open ContinuousLinearMap InnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def greedyProjectionTrial (τ : ℝ) (Q : E →L[ℂ] E) (x : E) : E →L[ℂ] E :=
  if ‖greedyProjectionResidual Q x‖ < τ then Q else greedyProjectionUpdate Q x

theorem greedyProjectionTrial_is_projection {τ : ℝ} (hτ : 0 < τ)
    (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) (x : E) : IsStarProjection (greedyProjectionTrial τ Q x) := by
  rw [greedyProjectionTrial]
  split_ifs with h
  · exact hQ
  · apply greedyProjectionUpdate_is_projection Q hQ x
    intro hx
    have hNorm : ‖greedyProjectionResidual Q x‖ = 0 := norm_eq_zero.mpr hx
    exact h (by linarith)

theorem greedyProjectionTrial_trace [FiniteDimensional ℂ E] {τ : ℝ} (hτ : 0 < τ)
    (Q : E →L[ℂ] E) (x : E) :
    (greedyProjectionTrial τ Q x).toLinearMap.trace ℂ E = Q.toLinearMap.trace ℂ E +
      if ‖greedyProjectionResidual Q x‖ < τ then 0 else 1 := by
  rw [greedyProjectionTrial]
  split_ifs with h
  · simp
  · apply greedyProjectionUpdate_trace
    intro hx
    have hNorm : ‖greedyProjectionResidual Q x‖ = 0 := norm_eq_zero.mpr hx
    exact h (by linarith)

end PeriodicBands
