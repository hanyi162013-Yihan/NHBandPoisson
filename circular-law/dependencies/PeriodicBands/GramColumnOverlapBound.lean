module

public import PeriodicBands.FrameOverlapLoss

/-! # A normalized Gram column gives a norm lower bound without a singular-vector decomposition -/

@[expose] public section
noncomputable section
open InnerProductSpace
namespace PeriodicBands
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option maxHeartbeats 2200000

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem gram_column_norm_lower (T : E →L[ℂ] F) (e : E) (he : ‖e‖ = 1) :
    ‖T e‖ ^ 2 ≤ ‖T.adjoint (T e)‖ := by
  have h := norm_inner_le_norm (𝕜 := ℂ) e (T.adjoint (T e))
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), he, one_mul] at h
  exact h

theorem gram_column_normalized_overlap_lower (T : E →L[ℂ] F) (e u : E)
    (he : ‖e‖ = 1) (hTe : T e ≠ 0) :
    ‖T e‖ * ‖inner ℂ u (((‖T.adjoint (T e)‖⁻¹ : ℝ) : ℂ) • T.adjoint (T e))‖ ≤ ‖T u‖ := by
  let z := T.adjoint (T e)
  let w := ((‖z‖⁻¹ : ℝ) : ℂ) • z
  have hPos : 0 < ‖T e‖ := norm_pos_iff.mpr hTe
  have hGram : ‖T e‖ ^ 2 ≤ ‖z‖ := gram_column_norm_lower T e he
  have hz : 0 < ‖z‖ := lt_of_lt_of_le (sq_pos_of_pos hPos) hGram
  have hNorm : ‖inner ℂ u w‖ = ‖z‖⁻¹ * ‖inner ℂ (T e) (T u)‖ := by
    dsimp only [w]
    rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), norm_inner_symm u z]
    dsimp only [z]
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hEq : ‖z‖ * ‖inner ℂ u w‖ = ‖inner ℂ (T e) (T u)‖ := by
    rw [hNorm, ← mul_assoc, mul_inv_cancel₀ hz.ne', one_mul]
  have hC := norm_inner_le_norm (𝕜 := ℂ) (T e) (T u)
  change ‖T e‖ * ‖inner ℂ u w‖ ≤ ‖T u‖
  apply (mul_le_mul_iff_right₀ hPos).mp
  calc
    ‖T e‖ * (‖T e‖ * ‖inner ℂ u w‖) = ‖T e‖ ^ 2 * ‖inner ℂ u w‖ := by ring
    _ ≤ ‖z‖ * ‖inner ℂ u w‖ := mul_le_mul_of_nonneg_right hGram (norm_nonneg _)
    _ = ‖inner ℂ (T e) (T u)‖ := hEq
    _ ≤ ‖T e‖ * ‖T u‖ := hC

end PeriodicBands
