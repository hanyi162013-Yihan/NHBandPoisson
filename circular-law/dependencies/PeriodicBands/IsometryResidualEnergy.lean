module

public import PeriodicBands.GaussianFrameCompression

/-! # The residual orthogonal to an isometry has exactly the missing projection energy -/

@[expose] public section
noncomputable section
open InnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2000000

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem isometry_residual_norm_sq (J : E →ₗᵢ[ℂ] F) (e : F) :
    ‖e - J (J.toContinuousLinearMap.adjoint e)‖ ^ 2 =
      ‖e‖ ^ 2 - ‖J.toContinuousLinearMap.adjoint e‖ ^ 2 := by
  have hInner : inner ℂ e (J (J.toContinuousLinearMap.adjoint e)) =
      inner ℂ (J.toContinuousLinearMap.adjoint e) (J.toContinuousLinearMap.adjoint e) := by
    exact (ContinuousLinearMap.adjoint_inner_left J.toContinuousLinearMap (J.toContinuousLinearMap.adjoint e) e).symm
  rw [norm_sub_sq (𝕜 := ℂ), hInner, inner_self_eq_norm_sq_to_K, J.norm_map]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, RCLike.re_eq_complex_re, Complex.ofReal_re]
  ring

theorem isometry_coordinate_loss_triangle (J : E →ₗᵢ[ℂ] F) (e x : F) :
    ‖inner ℂ e x‖ ≤ ‖inner ℂ (J.toContinuousLinearMap.adjoint e) (J.toContinuousLinearMap.adjoint x)‖ +
      ‖e - J (J.toContinuousLinearMap.adjoint e)‖ * ‖x‖ := by
  have hEq : inner ℂ e x = inner ℂ (J.toContinuousLinearMap.adjoint e) (J.toContinuousLinearMap.adjoint x) +
      inner ℂ (e - J (J.toContinuousLinearMap.adjoint e)) x := by
    rw [inner_sub_left]
    have hAdj := ContinuousLinearMap.adjoint_inner_right J.toContinuousLinearMap
      (J.toContinuousLinearMap.adjoint e) x
    change inner ℂ (J.toContinuousLinearMap.adjoint e) (J.toContinuousLinearMap.adjoint x) =
      inner ℂ (J (J.toContinuousLinearMap.adjoint e)) x at hAdj
    rw [hAdj]
    abel
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add (le_refl _) (norm_inner_le_norm (𝕜 := ℂ) _ _))

end PeriodicBands
