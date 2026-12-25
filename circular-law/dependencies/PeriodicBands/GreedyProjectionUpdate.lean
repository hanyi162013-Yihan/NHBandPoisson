module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-! # The explicit orthogonal projection update for an accepted greedy row

The residual and normalized rank-one update are concrete continuous-linear
operators. Orthogonal projection and trace increment are proved algebraically.
-/

@[expose] public section
noncomputable section
open ContinuousLinearMap InnerProductSpace
open scoped ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3500000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

def greedyProjectionResidual (Q : E →L[ℂ] E) (x : E) : E := x - Q x

def greedyProjectionUnitResidual (Q : E →L[ℂ] E) (x : E) : E :=
  ((‖greedyProjectionResidual Q x‖⁻¹ : ℝ) : ℂ) • greedyProjectionResidual Q x

def greedyProjectionUpdate (Q : E →L[ℂ] E) (x : E) : E →L[ℂ] E :=
  Q + InnerProductSpace.rankOne ℂ (greedyProjectionUnitResidual Q x) (greedyProjectionUnitResidual Q x)

theorem greedyProjectionResidual_in_kernel (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) (x : E) :
    Q (greedyProjectionResidual Q x) = 0 := by
  have hIdem : Q (Q x) = Q x := congrArg (fun T : E →L[ℂ] E => T x) hQ.isIdempotentElem.eq
  rw [greedyProjectionResidual, map_sub, hIdem, sub_self]

theorem greedyProjectionUnitResidual_in_kernel (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) (x : E) :
    Q (greedyProjectionUnitResidual Q x) = 0 := by
  simp only [greedyProjectionUnitResidual, map_smul, greedyProjectionResidual_in_kernel Q hQ x, smul_zero]

theorem greedyProjectionUnitResidual_norm (Q : E →L[ℂ] E) (x : E)
    (hx : greedyProjectionResidual Q x ≠ 0) : ‖greedyProjectionUnitResidual Q x‖ = 1 :=
  by
    rw [greedyProjectionUnitResidual, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)

theorem greedyProjectionUpdate_is_projection (Q : E →L[ℂ] E) (hQ : IsStarProjection Q) (x : E)
    (hx : greedyProjectionResidual Q x ≠ 0) : IsStarProjection (greedyProjectionUpdate Q x) := by
  have hUnit := greedyProjectionUnitResidual_norm Q x hx
  have hRank := InnerProductSpace.isStarProjection_rankOne_self (𝕜 := ℂ) hUnit
  apply hQ.add hRank
  change Q ∘L InnerProductSpace.rankOne ℂ (greedyProjectionUnitResidual Q x) (greedyProjectionUnitResidual Q x) = 0
  rw [InnerProductSpace.comp_rankOne, greedyProjectionUnitResidual_in_kernel Q hQ x]
  ext y
  simp

theorem greedyProjectionUpdate_trace [FiniteDimensional ℂ E] (Q : E →L[ℂ] E) (x : E)
    (hx : greedyProjectionResidual Q x ≠ 0) :
    (greedyProjectionUpdate Q x).toLinearMap.trace ℂ E = Q.toLinearMap.trace ℂ E + 1 := by
  have hUnit := greedyProjectionUnitResidual_norm Q x hx
  rw [greedyProjectionUpdate, ContinuousLinearMap.toLinearMap_add, map_add,
    InnerProductSpace.trace_rankOne, inner_self_eq_norm_sq_to_K, hUnit]
  simp

end PeriodicBands
