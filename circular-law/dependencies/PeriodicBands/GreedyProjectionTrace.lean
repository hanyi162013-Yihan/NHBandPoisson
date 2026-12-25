module

public import PeriodicBands.GreedyProjectionUpdate

/-! # Trace and fullness of finite-dimensional orthogonal projections -/

@[expose] public section
noncomputable section
open ContinuousLinearMap
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]

theorem starProjection_trace_eq_range_finrank (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) :
    Q.toLinearMap.trace ℂ E = (Module.finrank ℂ Q.range : ℂ) :=
  by
    have hIdem : IsIdempotentElem Q.toLinearMap := hQ.isIdempotentElem.toLinearMap
    exact LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range Q.toLinearMap hIdem)

theorem starProjection_eq_one_of_full_trace (Q : E →L[ℂ] E) (hQ : IsStarProjection Q)
    (hTrace : Q.toLinearMap.trace ℂ E = (Module.finrank ℂ E : ℂ)) : Q = 1 := by
  have hOther : ((1 - Q).toLinearMap).trace ℂ E = 0 := by
    change (LinearMap.trace ℂ E) (1 - Q.toLinearMap) = 0
    rw [map_sub, LinearMap.trace_one, hTrace, sub_self]
  have hIdem : IsIdempotentElem ((1 - Q).toLinearMap) := hQ.one_sub.isIdempotentElem.toLinearMap
  have hZero := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hIdem hOther
  have hZeroCLM : (1 : E →L[ℂ] E) - Q = 0 := by
    ext x
    exact congrArg (fun f : E →ₗ[ℂ] E => f x) hZero
  exact (sub_eq_zero.mp hZeroCLM).symm

theorem starProjection_trace_real_bounds (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) :
    (Q.toLinearMap.trace ℂ E).re ∈ Set.Icc 0 (Module.finrank ℂ E : ℝ) := by
  rw [starProjection_trace_eq_range_finrank Q hQ]
  simp only [Complex.natCast_re]
  have hDim : Module.finrank ℂ Q.range ≤ Module.finrank ℂ E := Submodule.finrank_le _
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast hDim⟩

end PeriodicBands
