module

public import PeriodicBands.ProjectionRangeCoisometry

/-! # Accepted updates retain the old range and fix the new row -/

@[expose] public section
noncomputable section
open ContinuousLinearMap InnerProductSpace
open scoped ComplexInnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem greedyProjectionResidual_eq_norm_smul_unit (Q : E →L[ℂ] E) (x : E)
    (hx : greedyProjectionResidual Q x ≠ 0) :
    greedyProjectionResidual Q x = ((‖greedyProjectionResidual Q x‖ : ℝ) : ℂ) •
      greedyProjectionUnitResidual Q x := by
  rw [greedyProjectionUnitResidual, smul_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), Complex.ofReal_one, one_smul]

theorem greedyProjectionUnitResidual_inner_fixed (Q : E →L[ℂ] E) (hQ : IsStarProjection Q)
    (x y : E) (hy : Q y = y) : ⟪greedyProjectionUnitResidual Q x, y⟫ = 0 := by
  have hSym := hQ.isSymmetricProjection.isSymmetric (greedyProjectionUnitResidual Q x) y
  change ⟪Q (greedyProjectionUnitResidual Q x), y⟫ = ⟪greedyProjectionUnitResidual Q x, Q y⟫ at hSym
  rw [greedyProjectionUnitResidual_in_kernel Q hQ x, hy, inner_zero_left] at hSym
  exact hSym.symm

theorem greedyProjectionUpdate_preserves_fixed (Q : E →L[ℂ] E) (hQ : IsStarProjection Q)
    (x y : E) (hy : Q y = y) : greedyProjectionUpdate Q x y = y := by
  simp only [greedyProjectionUpdate, add_apply, InnerProductSpace.rankOne_apply,
    greedyProjectionUnitResidual_inner_fixed Q hQ x y hy, zero_smul, add_zero, hy]

theorem greedyProjectionUpdate_fixes_unit (Q : E →L[ℂ] E) (hQ : IsStarProjection Q)
    (x : E) (hx : greedyProjectionResidual Q x ≠ 0) :
    greedyProjectionUpdate Q x (greedyProjectionUnitResidual Q x) = greedyProjectionUnitResidual Q x := by
  simp only [greedyProjectionUpdate, add_apply, greedyProjectionUnitResidual_in_kernel Q hQ x,
    InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K,
    greedyProjectionUnitResidual_norm Q x hx]
  simp

theorem greedyProjectionUpdate_fixes_row (Q : E →L[ℂ] E) (hQ : IsStarProjection Q)
    (x : E) (hx : greedyProjectionResidual Q x ≠ 0) : greedyProjectionUpdate Q x x = x := by
  have hIdem : Q (Q x) = Q x := congrArg (fun T : E →L[ℂ] E => T x) hQ.isIdempotentElem.eq
  have hSplit : x = Q x + ((‖greedyProjectionResidual Q x‖ : ℝ) : ℂ) •
      greedyProjectionUnitResidual Q x := by
    rw [← greedyProjectionResidual_eq_norm_smul_unit Q x hx, greedyProjectionResidual]
    abel
  calc
    greedyProjectionUpdate Q x x = greedyProjectionUpdate Q x
        (Q x + ((‖greedyProjectionResidual Q x‖ : ℝ) : ℂ) • greedyProjectionUnitResidual Q x) :=
      congrArg (greedyProjectionUpdate Q x) hSplit
    _ = Q x + ((‖greedyProjectionResidual Q x‖ : ℝ) : ℂ) • greedyProjectionUnitResidual Q x := by
      rw [map_add, map_smul, greedyProjectionUpdate_preserves_fixed Q hQ x (Q x) hIdem,
        greedyProjectionUpdate_fixes_unit Q hQ x hx]
    _ = x := hSplit.symm

theorem greedyProjectionUnitResidual_diagonal (Q : E →L[ℂ] E) (hQ : IsStarProjection Q)
    (x : E) (hx : greedyProjectionResidual Q x ≠ 0) :
    ⟪greedyProjectionUnitResidual Q x, x⟫ = ((‖greedyProjectionResidual Q x‖ : ℝ) : ℂ) := by
  have hIdem : Q (Q x) = Q x := congrArg (fun T : E →L[ℂ] E => T x) hQ.isIdempotentElem.eq
  have hSplit : x = Q x + ((‖greedyProjectionResidual Q x‖ : ℝ) : ℂ) •
      greedyProjectionUnitResidual Q x := by
    rw [← greedyProjectionResidual_eq_norm_smul_unit Q x hx, greedyProjectionResidual]
    abel
  conv_lhs => arg 3; rw [hSplit]
  rw [inner_add_right, greedyProjectionUnitResidual_inner_fixed Q hQ x (Q x) hIdem,
    inner_smul_right, inner_self_eq_norm_sq_to_K, greedyProjectionUnitResidual_norm Q x hx]
  simp

end PeriodicBands
